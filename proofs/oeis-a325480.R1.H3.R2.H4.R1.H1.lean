import OMAReductions.R_oeis_a325480_R1_H3_R2_H4_R1

/-!
# A325480 at width 39, seeds 0 through 32 except 12

The owner of 2 is at 38.  For each seed we place 5 at every allowable
position, then choose which prime to place next separately in each branch.
The certificates below specify pivots and sets of incompatible ranks.

Based on @parton69's modular sieve, @adammcarter's free-order verifier
in PR #227252 and @jlech42's width-39 adaptation in PR #272765.
The certificates were generated afresh. To reduce checking time we
implement the cofactor loop, rank checks and offset loops by primitive
recursion. The step lemmas recover their original defining equations.
A compact encoding of near-full
classes makes it possible to include all 32 search trees in one file.
The verifier checks every decoded class. Children outside the union
of verified masks must still be proved individually.
-/

open private A325480Modular.divisorChoices from OMAReductions.R_oeis_a325480_R1_H3_R2

noncomputable section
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

private abbrev pickB {α : Type} (b : Bool) (y n : α) : α := Bool.rec (motive := fun _ => α) n y b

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

def fcompat (T r : Nat) (ks : List (Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun x _ ih => (fun g => pickB (Nat.beq (Nat.mod r g) (Nat.mod x.2 g)) ih false)
      (Nat.gcd T x.1)) ks

def fcr (c : Nat) (ks : List (Nat × Nat)) (ts : List (Nat × Nat × Nat × Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => List (Nat × Nat) → Bool)
    (fun _ => false)
    (fun t _ ih k =>
      (fun m r => pickB (Nat.blt r m)
        (pickB (fcompat m r k) (ih ((m,r)::k)) true) true)
        t.2.2.2.1 (frank c t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2))
    ts ks

def fallK (g : Nat → Bool) (q e a : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) g
    (fun _ ih x => pickB (g x) (ih (Nat.mul x q)) false) e a

def fall (f : Nat → Bool) (l : List (Nat × Nat)) (a : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) f
    (fun x _ ih => fallK ih x.1 x.2) l a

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

def fvalid (N j : Nat) (s : List (Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih =>
    pickB (Nat.beq j x.2) false (pickB (Nat.blt (fdist j x.2) N) ih false)) s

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

private theorem pickAnd (a b : Bool) : pickB a b false = (a && b) := by cases a <;> rfl

private theorem pickPass (a b c : Bool) :
    pickB a (pickB b c true) true = (bif a && b then c else true) := by
  cases a <;> cases b <;> rfl

theorem fallKStep (g : Nat → Bool) (q e acc : Nat) :
    fallK g q (e+1) acc = (g acc && fallK g q e (Nat.mul acc q)) :=
  pickAnd (g acc) (fallK g q e (Nat.mul acc q))

theorem fallStep (f : Nat → Bool) (q e : Nat) (rest : List (Nat × Nat)) (acc : Nat) :
    fall f ((q,e)::rest) acc = fallK (fun a => fall f rest a) q e acc := rfl

theorem fcompatStep (T r T2 r2 : Nat) (ks : List (Nat × Nat)) :
    fcompat T r ((T2,r2)::ks) =
      ((fun g => Nat.beq (Nat.mod r g) (Nat.mod r2 g)) (Nat.gcd T T2) && fcompat T r ks) :=
  pickAnd ((fun g => Nat.beq (Nat.mod r g) (Nat.mod r2 g)) (Nat.gcd T T2)) (fcompat T r ks)

theorem fcrStep (c : Nat) (known : List (Nat × Nat)) (f m di T tb : Nat)
    (rest : List (Nat × Nat × Nat × Nat × Nat)) :
    fcr c known ((f,m,di,T,tb) :: rest) =
      ((fun r => bif Nat.blt r T && fcompat T r known then fcr c ((T,r) :: known) rest else true)
        (frank c f m di T tb)) :=
  let r := frank c f m di T tb
  pickPass (Nat.blt r T) (fcompat T r known) (fcr c ((T,r) :: known) rest)

theorem fvalidStep (N j q i : Nat) (r : List (Nat × Nat)) :
    fvalid N j ((q,i)::r) = (!(Nat.beq j i) && Nat.blt (fdist j i) N && fvalid N j r) := by
  change pickB (Nat.beq j i) false (pickB (Nat.blt (fdist j i) N) (fvalid N j r) false) = _
  cases Nat.beq j i <;> cases Nat.blt (fdist j i) N <;> rfl

theorem fallK_eq (g : ℕ → Bool) (q : ℕ) : ∀ (e acc : ℕ),
    fallK g q e acc = (List.range (e+1)).all fun k => g (acc * q^k)
  | 0, acc => by change g acc = _; simp
  | e+1, acc => by
    rw [fallKStep, fallK_eq g q e, List.range_succ_eq_map (n := e+1), List.all_cons, List.all_map]
    simp [Function.comp_def, pow_succ', mul_assoc]

theorem dc_nil : A325480Modular.divisorChoices [] = [1] := rfl

theorem dc_cons (p e : ℕ) (rest : List (ℕ × ℕ)) : A325480Modular.divisorChoices ((p,e) :: rest) =
    (List.range (e+1)).flatMap fun k => (A325480Modular.divisorChoices rest).map fun d => p^k*d := by
  rw [A325480Modular.divisorChoices]

theorem fall_eq (f : ℕ → Bool) : ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
    fall f l acc = (A325480Modular.divisorChoices l).all fun d => f (acc * d)
  | [], acc => by change f acc = _; simp [dc_nil]
  | (q,e) :: rest, acc => by
    rw [fallStep, fallK_eq, dc_cons, List.all_flatMap]
    congr 1; funext k
    rw [fall_eq f rest, List.all_map]
    simp [Function.comp_def, mul_assoc]

theorem fcompat_eq (T r : ℕ) : ∀ known : List (ℕ × ℕ), fcompat T r known = compatibleWith (T,r) known
  | [] => rfl
  | (T2,r2) :: rest => by
    rw [fcompatStep, fcompat_eq T r rest]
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
  | [], known => by change false = _; simp [checkedRanks]
  | t :: rest, known => by
    show fcr c known ((PreparedTest.factor t,PreparedTest.modulus t,PreparedTest.deltaInverse t,
      PreparedTest.period t,PreparedTest.table t) :: rest.map tup) = _
    rw [fcrStep, checkedRanks]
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
    rw [fvalidStep, fvalid_eq N j r]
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

def fbits (n j m : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih i => pickB (fbit m i) (i :: ih (Nat.succ i)) (ih (Nat.succ i))) n j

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

/-- Either list the full bitmap, or recover it from the unused interval
by omitting zero, one, or two further offsets. This only selects candidates
for `fclass`, so soundness does not depend on the encoder. -/
def maskBase (c : ℕ) : ℕ :=
  match Nat.mod (Nat.div c 16) 4 with
  | 0 => 1
  | 1 => 128
  | 2 => 16384
  | _ => 151115727451828646838272

def placed : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_,i) :: st => Nat.add (Nat.shiftLeft 1 (Nat.mod i 80)) (placed st)

def slots (st : List (ℕ × ℕ)) (acc : ℕ) : ℕ :=
  Nat.sub (Nat.sub (Nat.sub (Nat.shiftLeft 1 (Nat.add 39 (flo st 38)))
    (Nat.shiftLeft 1 (Nat.mod (Nat.sub (fhi st 38) 38) 80))) (placed st)) acc

def maskBits (st : List (ℕ × ℕ)) (acc c : ℕ) : ℕ :=
  let x := Nat.mod (Nat.div c 64) (maskBase c)
  match Nat.mod (Nat.div c 16) 4 with
  | 0 => slots st acc
  | 1 => Nat.sub (slots st acc) (Nat.shiftLeft 1 x)
  | 2 => Nat.sub (Nat.sub (slots st acc) (Nat.shiftLeft 1 (Nat.mod x 128)))
      (Nat.shiftLeft 1 (Nat.div x 128))
  | _ => x

/-- Read n class checks: digit k (pivot index), then two length bits and a mask of offsets. Returns the union mask. -/
def hcls (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (C : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, acc, c => some (acc, c)
  | n+1, acc, c =>
    match st[Nat.mod c 16]? with
    | none => none
    | some pv =>
      (fun m => bif fclass N st rest pv C (fbits 80 0 m) then
          hcls N st rest C n (Nat.lor acc m) (Nat.div (Nat.div c 64) (maskBase c))
        else none) (Nat.mod (maskBits st acc c) 1208925819614629174706176)

/-- Children of st by prime p, offsets j..j+n-1, skipping offsets in mask. -/
def hkids (N p : Nat) (f : List (Nat × Nat) → Nat → Option Nat) (st : List (Nat × Nat)) (mask n j c : Nat) : Option Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ r => some r)
    (fun _ ih i r => pickB (fbit mask i) (ih (Nat.succ i) r)
      (pickB (fvalid N i st)
        (Option.rec (motive := fun _ => Option Nat) none
          (fun rr => ih (Nat.succ i) rr) (f ((p,i)::st) r))
        (ih (Nat.succ i) r))) n j c

/-- One node. Digit 0, m: place prime m, every child below. Digit 15, m, n, n classes: place prime m,
class-covered children skipped. Digit k+1: dead by pivot st[k]. -/
theorem fbitsStep (n j m : Nat) :
    fbits (n+1) j m = (bif fbit m j then j :: fbits n (Nat.succ j) m else fbits n (Nat.succ j) m) := by
  change pickB (fbit m j) (j :: fbits n (Nat.succ j) m) (fbits n (Nat.succ j) m) = _
  cases fbit m j <;> rfl

theorem hkidsStep (N p : Nat) (f : List (Nat × Nat) → Nat → Option Nat)
    (st : List (Nat × Nat)) (mask n j c : Nat) :
    hkids N p f st mask (n+1) j c =
      (bif fvalid N j st && !(fbit mask j) then
        match f ((p,j) :: st) c with
        | none => none
        | some c' => hkids N p f st mask n (Nat.succ j) c'
      else hkids N p f st mask n (Nat.succ j) c) := by
  change pickB (fbit mask j) (hkids N p f st mask n (Nat.succ j) c)
    (pickB (fvalid N j st)
      (Option.rec (motive := fun _ => Option Nat) none
        (fun r => hkids N p f st mask n (Nat.succ j) r) (f ((p,j)::st) c))
      (hkids N p f st mask n (Nat.succ j) c)) = _
  cases fbit mask j <;> cases fvalid N j st <;> cases f ((p,j)::st) c <;> rfl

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
  | 0, j => by change z ∈ ([] : List ℕ) ↔ _; simp; omega
  | n+1, j => by
    rw [fbitsStep]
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
      cases hf : fclass N st rest pv C (fbits 80 0 (Nat.mod (maskBits st acc c) 1208925819614629174706176)) with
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
              have hx : Nat.mod (maskBits st acc c) 1208925819614629174706176 < 2^j :=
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
    rw [hkidsStep] at h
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

theorem r39 : ownerRemainder 39 = 23 :: [11,13,5,7,17,19,29,31,37] := by decide


set_option maxHeartbeats 0 in
abbrev top0 : Free.Cover 39 (Cert.seedSt 39 0) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,0),(2,38)] 0 0 7 0x12e908789b480000000007be7ffff75813789d4857c4ba421e24d214f20e809f8974843c4ba421e229016f12690a78000000000b36abfdafb111f12690a78974843ccea42be275215f20e80a7908404fc014f0843c20000000000adb56daa66043e25d210f244809f89a4047c8ea027e271013f12690a799f485bc4ba421e25d210f00000000010fc1ae3466223e24d214f080000000006bcfeef7d5893788b404fc81a029e2695014f23a809f8974843c49a429e24d214f12690a78974843c49a429e0000000002defabe426c447ccfa42de10000000000b1f58fac5b021f12e908798840000000001feeff77f2c087cd12021e25d210f0000000001a7fdf3bbb6223e24d214f12690a7820000000001dfe7bbfcac093c49a429e25d210f33a90af8888405fc8f2029e26d013f12690a789d4857c92a42fe00000000014ff97725ac447c217f080000000003baff775f98127907404fc92a42fe495217f12690a789c404fc48a02fe24d214f12690a7800000000077fabf4fa3111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,0),(2,38)] 0 7 14 0x695217f12e90878229e00879034053c44cd02229e00000000034ff1ed7fcc447c10000000000eff3dd7e76049e67d114f0857c842027e1087985404fc8fa229e247d114f23c80a789d4857ccfa229e0000000003cdd0f675ec447ccf2229e679114f12690a7842de00bf820000000003ff73ff6e6c093c4b202fe479114f12690a78000000000b1beef9bfb111f33a88a799d4453ccea229e10000000000ffbbffe77b024f004fc8ea229e6210a791d4453c8ea229e610000000000bfd5feaef3121f12e9087800000000076965cce7b111f085fc4ba421e25d210f085bc45a027e421014f12690a7802fe611013f134a80a79204053c4ba421e24d214f0800000000077fbbfd9fd810f99d4857c2000000000064c9932646245e0000000000d668bd0cec447c49a429e25d210f004fc4ba421e10879034053c4922029e689010f12690a78934853c0000000007bf03be8fd888f891484fc4ba421e225013f210809f8027e100000000008bf45fa0fb021f12e90879134853c89a429e27d013f23c80a78000000000e7e272ddfb111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,0),(2,38)] 0 14 22 0x25d210f12690a79134853c92a42fe409114f12690a79824453ccf2029e609114f12690a799f485bc0000000007b7f2b8f55888f9814453ccba421e10b798a404fcc3a029e605114f330288a799814453ccfa42de0000000003972afd4fec447c114f0453c4ba421e08a78229e40d014f130453ccfa42de08a799d4857c214f00000000006ddd3f9d46223e275215f32690a79934853c92a229e40d014f124880a789a24043c20000000001f3ff9ffcf6243e0000000003cf598f7dec447cd22229e25d210f34888a79a44453cc4202fe25d210f124888a7988405fcd22229e679014f34888a799d4857c0000000006b7d286cfd888f9934853cd1a229e48d114f22690a79a34453c49202fe68d114f34688a79a34453ccfa42de68d114f00000000016ffd463d76223e25d210f34488a7842de489114f24488a79224453cd12229e689114f34488a7800000000075fefcded3111f12e9087842de685114f21080a798d4047c82a029e6485114f24080a79214453c4ba421e25d210f33e90b78000000000f4cafc0feb111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,0),(2,38)] 0 22 30 0x215f080000000006abb55daad890f842be40d014f10857c013f12e90878934853c49a429e24d214f0857c49a429e0000000002dcfabe436c447ccfa42de225114f21288a7988894453cd12021e225114f0000000001a77df3bbf6223e221114f11088a78884453c49a429e421114f43a90af89084453c8f2029e009f8934853c442229e221114f0000000000a7bcbb92f6223e10bf840000000001dd3fbbafec093c83a229e495217f20e88a78423e271013f12280bf8934853c83a229e0000000001dfaafd3eac447cc12221e631112f31088a789074057c82a02be411014f0057c4010f130c88af9824443cc62225e0000000003aa8d54ff4c05fc217f3085bc82a229e22d013f20680a789a54053c92a42fe415114f080000000001fbcfde7ed890f89d4857c82a229e24d214f20a88a78974843c0000000003a5d574f41888f8421e610879034053c210f24280a7802fe10879844453cc22229e00000000035fb3db676c447ccfa42de64d214f32690a79934853c215f31280a7889404fc842027e10878925485fccf2029e64d214f33e90b78000000000d124f6dd7b111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,0),(2,38)] 0 30 36 0x67d216f12a98000000000d5fb5e7fab027f12690a78974843c4ba421ea5d210f244809f8974843c49a429e271013f12a80bf89d4857ccfa42de25d210f0000000001a87de99ae6223e10bf8974843c48a427e10b788b404fc842029e24d214f20680a79134853c44aa02de481014f12e90878934853c49a429e10000000000eff77fbbfb021f122909f891484fc00000000012cd17a19d888f8974843c842027e25d210f0843c81a029e2491014f12e80bf8934853c49a429e0000000003df81df57ec447c48a427e25d210f112809f908404fc8fa42de100000000008bf45fa2fb021f12e90879134853c89a429e27d013f23c80a78000000000e3e272dffb111f12e908789b480000000007ae7fffff5813789d4857c216f12690a7842de25d210f085bc4d202de24d214f000000000162d57fb7f6223e25d210f12690a79974843c82a029e419013f22690a78429e269011f23a809f89c404fc49a429e675215f33a90af8000000000c6f8df1bab111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,0),(2,38)] 0 36 77 0x45260000000001d5fd7ebfac89bc217f085fc217f0843c42a027e44d214f122690a791e4053c4ea42be100000000003fef7fbd7b026f0000000000e6e87bbaf6223e10000000000b05d82ec13121f12690a7842de24d214f080000000000bfd5feafd810f896405fc49a429e479014f12690a78000000000b1beef9bfb111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,0),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,0),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed0 : checkOwnerSeed 39 0 = true :=
  Free.cover_seed r39 (by decide) top0

set_option maxHeartbeats 0 in
abbrev top1 : Free.Cover 39 (Cert.seedSt 39 1) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,1),(2,38)] 0 0 8 0x217f33c90af842fe10bf842fe235017f11080000000016dfb6fda7b810f89e4857c00000000133f4ebde7b888f842fe10bf842fe279215f004fc812029e210bf842fe475013f085fc000000001763e96df3b888f842fe1000000000041aa8d5463121f085fc20000000004fbeedf7cce049e261210f212809f842fe411014f24090b79274053c91a027e23d017f0043c47a02fe271013f085fc217f000000000549d14b32ee223e10bf8984843c216f13c90af84000000000be4fddffedc09fc010f1309087891f4053c217f13090878984843c50242de261210f0000000001d33aff1d46223e26120000000001dff5eff7ae04de10bf9044053c4c2421e475013f085fc217f13c90af8000000002edfd7f9b57111f0c00000000055ffbffdb391378984843cc91a029e265011f0000000005cffbf77fce223e261210f085fc4a2429e10bf842fe10bf842fe411014f13090878a8f0b00bf89c404fc4f242be10bf800000000086e9fb9bd3111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,1),(2,38)] 0 8 15 0x217f1309087842fe10bf8984843cc490a229e47d014f085fc217f24288a789b4847ccda423e10bf8000000000e9bd7a9e23111f085fcd02229e10bf9204453c217f24880a79204453c217f085fc00000000137debb8ff9888f842fe67d114f130908784000000000b37dbbedddc487ccfa229e60d010f0843c8fa229e495014f085fc217f085fc00000000103f4f71efb888f842fe261210f004fc852027e421013f23c88a7906404fc92a029e479114f085fc8f2229e475013f13c90af842fe10bf842fe261210f085fc217f00000000055f23cc2a06223e679215f04000000001679f3cf1e3810f840000000003870e1c385c48bc217f20880a7842fe10bf842fe23d017f0043c4c2421e10bf8000000000edec95af77111f33c90af842fe610bf9a0485bc10000000005fffaffef4e049e10bf88984843ccfa027e47d014f080000000015dfeeff37b810f842fe261210f0c0000000017d3f6bbbdb91378984843c4a2429e00000000093cf1f2868c447c217f13c90af8984843c217f300808789e4857c8f2027e475013f1309087842fe10bf80000000006f7dfe3337111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,1),(2,38)] 0 15 24 0x30888a78a0485bc217f20c80a7842fe411114f085fc4a2429e0000000009bdd7fcbfcc447c217f085fccea02de495014f130908799b4047cc217f085fc00000000177fc735fb9888f9944853c217f1309087842fe10bf986404fc217f134090b799d404fcc12229e10bf8000000000c7ec3b9ef7111f0457c217f124e88af862fe685014f005bcd3a22be0000000003edf2efcfdc05fc3000000000089712e25c6243e080000000025f6bcd7da7021f31080a79804457cc0222be18000000000c4b89712e3121f0000000000200000404620000000009bf9f797b5c09fcd2a229e100000000026bffeef7f7120f085fcc42029e695114f30c809f842fe10bf9a54453cd2a229e675013f13c90af842fe68d213f0000000001dbb0dc7ec6223e261210f334888a798d405fc217f34888a79a14053c217f332808f842fe10bf8000000002cfede43f57111f320c809f91d404fc50242de68d114f085fc00000000177fefddfc3888f842fe222000000000b7f7f77fedc443c114f24488a784000000000b7dffe7bfdc093c217f212809f907404fc016f24e80a7842fe00bf802fe489114f24488a780000000028749a53ef7111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,1),(2,38)] 0 24 32 0x4c2421e419013f1085fc8ea027e10bf8000000002edfdbb9ff7111f0857c200000000059c7cf3e78e043e10bf840000000009f3ddbefb9c093c215f085fc822029e10af9274053c215f0857c010f1110000000005fdaffd7fee023e271013f085fc215f000000000549d14b33ee223e10bf8984843c216f33c90af84000000000be4fddfffdc09fc872023e261210f123e80a7842fe261210f13090879a0485bc4c2421e0000000003a475fe3b8c447c300000000055e7ffefcee241e10bf9044053c84a229e475013f085fc217f34090b78000000002edbd7f9b77111f080000000017767d7fffb89378984843cc91a029e665011f0000000005cfbbf77fee223e18bf88d4043cc3a22be61d115f0c5fc44862025e40d110f1120e88af862fe18bf9984057c110f0000000001548b3af6ae02fe619114f085fcd0242de10bf842fe10bf842fe411014f30c88a782000000000bd78f5ebd5c08bc832229e681216f085fc0000000014370fdcdeb888f8421e10bf9a0485bc82a229e108789e4857cc82a229e10bf8854453c210f30a88a78000000002ed79fb2b87111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,1),(2,38)] 0 32 39 0x13090878984843c20000000000850a142846045e281216f212809f8421e235017f0053c010f085fc8ea027e10bf800000000207e9ee3df7111f085fc200000000055dfffffeae04de10000000002a3effc7df7024f0857c217f085fc84a027e421013f0843c832027e10bf8984843c49a02fe475013f085fc217f085fc0000000011340abd6f3888f892484fc41a4000000000b37ffebdf4c09bc200000000009122448906245e10bf9044053c217f005fc217f11e80bf8021e261210f085fc00000000066f64adfbb888f89e4857c217f085fc50242de100000000026cf9f3e7c7022f085fc44c2421e261210f23e80a784000000000aaff77fbbdc087c217f130908786000000000ba9fb5dfedc89bc4c2421e251214f00000000049e78f95346223e10bf89e4857c4c2421e10bf9804043c4f242be479013f23a809f8984843c217f085fc00000000033beff1b9b888f842de479215f085fc217f085fc46a02fe2210000000002dbf6dfb6f7021f13c90af800000000263e9d7bef7111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,1),(2,38)] 0 39 77 0x984843c217f085fc4c2421e62261210f23e80a7842fe10bf89e4857c4a2429e218b79b1d108f8000000000e9bd7b9e23111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,1),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,1),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed1 : checkOwnerSeed 39 1 = true :=
  Free.cover_seed r39 (by decide) top1

set_option maxHeartbeats 0 in
abbrev top2 : Free.Cover 39 (Cert.seedSt 39 2) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,2),(2,38)] 0 0 8 0x4000000001043821c10ac487c93a42fe10af9084053c014f0843c3000000000d3ff7e7fade049e245017f13290879254053c8f2027e27d215f000000000d9b835eebde223ea65210f085bc50a42de265210f21e908f909404fc22e12024f20a80a78994843c902029e265210f13290878a1485bc4ca421e000000001b4c8bfd731c447ccca421e24d213f30800000000274173a0b95811f9084053c4e202fe411013f124290b7921485bc4ca421e485216f33e90af8994843c0000000024f6da4bcb7888f927485fc4ca421e265210f08000000003313989cc47890f927485fc90a42de415014f25090a784000000001b7bfbdfdebc087c4f2027e265210f000000000d1da6eefb5e223e27d215f132908790b404fc84a027e41d013f140809f927485fc8f2027e465210f000000000d3f57f8df9e223e10000000002cbfff5ff87026f14290b790f4847c82a029e00bf89254053c902029e47d014f138809f84000000000a952a54a91c08bc4ca421e265210f0000000005be755e1ec6223e255214f13290878994843c4fa42be24d016f12a90a78000000000ddfbff3deb111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,2),(2,38)] 0 8 14 0x20a82b10a79a04453c902229e481114f20e809f9a04453cd02027e681114f13e90af9a04453c4ca421e00000000197ecbf53b9c447c4fa229e265210f3085bc8fa229e685216f132908791f4453c2000000000d17e8bf45de043e491014f24680a791f4453c8fa229e000000001243ebccfebc447c4ca421e665210f1329087889c1f108f98994843c4ca421e67d215f24280a798994843ccfa42be685216f13290879a1485bc0000000032fb97a2707888f91f4857ccca421e265210f0800000000054e6b735b1890f8994843c4e202fe491014f13290878994843ccfa42be000000001b07efcdb7bc447c4ca421e22707c423e26705c02de685216f1329087887404fc922027e265210f24e808789e404fc20000000005af5ebd6ad6045e000000001947ef4cdfbc447c4ca421e24d213f13290878994843c84a029e425013f004fc83a027e281013f13e809f8994843cd0a42de685216f132908780000000029f23fc6ae7111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,2),(2,38)] 0 14 23 0x265210f3116809f8421e080000000069ffaf3ff6f024f23c809f8994843c50a42de265210f14290b78994843c0000000032fd97fb197888f9844453cc42225e63d012f30888a78889844453d54222be0000000013beedd5ef3c05fc4ca421e265210f3208809f9244053cd4fa42be000000001b3fecddfebc447cc0222be691114f30088af905445fc493a021e691114f000000000dfcdf877fde02fe11b2d0937907404fcd02029e695114f000000000dbff7defede223e08a79a44453c216f34888a79a44453ccfa42be691010f24888a79a1485bc0000000034b7ddb9ff5888f842fe265210f334688a78994843c82a029e265210f24280a79204053cd0a42de68d114f34688a79a34453cd1a229e265210f34688a78954853c0000000022f75fc2503888f8994843c4ca421e689114f21080a79224453c912229e2491014f24488a79224453c0000000030fedc8bff7888f99f4857c200000000012e5cb972c6245e685216f34288a78994843c114f34288a79a1485bc90a229e485114f31880b799f4857c90a229e485114f33e90af800000000082fb627def111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,2),(2,38)] 0 23 30 0x93a42fe265210f132908784000000001a79f3cf9e3c487c93a42fe485216f20a80a79284853ccfa42be279013f132908780000000068e53777def111f31288a79894453c84a027e425114f140809f9094453c84a229e665210f000000000d3f57f8dfde223e621115f121088af9884457c422221e629114f11280a7898a4453c4c52229e22621115f31488a788898a4453c00000000304e487ff0180bf9874453cc3a229e63d211f005bc4ca421e200bf9204053c8fa029e265210f11484e213f30e88a79a7485fc4aa429e000000001b7caabc3d8c447c210f0843cc32229e685216f0843c210f20c88a789064453c49a02de685216f000000000c1ba7be7bde223e615114f30a88a78400000000197febefbbbc49bc2000000000cd7f6bfb5de243e265210f20a88a7927485fc82a229e4a1214f005fc82a229e69d010f20a88a7927485fcc2a229e27d215f0000000001b3b0967bce223e611114f212809f907404fc4822229e265210f12a90a78000000006dfe9ef7fc7111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,2),(2,38)] 0 30 36 0x1a1485bc4ca421e10000000006c8d7dffd8b126f132908789c405fc922029e265210f132908789f4857c00000000360fdf9bef7888f8994843c2000000000813c29e14d6243e2a705c02de685216f1329087887404fc017f13290879274043c4f2027e28782402fe685216f000000000c83f7a66fde223e10b7893484fc4ca421e265210f21280a7909404fc842027e41d013f140809f842de265210f085bc216f132908780000000029723fc6ee7111f13290879a1485bcd0a42de10af88b404fc842029e41d014f0843c1000000000cf777fbbfde043e265210f24a80a791e404fc4ca421e27d215f1329087980000000064983cf63eb111f5329087842de10af8994843c87a423e425013f080000000037efaffff5781279054053c215f24080a78994843c4ca421e10af9a1485bc4ca421e000000001b448bfd731c447ccca421e24d213f321080a789c405fc822027e2485216f24290b78994843c90a42de27d215f132908780000000049edb4979ef111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,2),(2,38)] 0 36 77 0x4ca421e265210f12a90a79084053c4e202fe455214f124880a78954853c4ca421e255214f00000000043fb722ffc6223e10bf8a1485bc30000000009aedff69fd644de265210f1329087842fe285216f20280879284853c217f13e90af8021e279013f13e90af800000000082fb637deb111f12a90a7842fe265210f1329087927485fc4ca421e229013f13290878994843c4ca421e240d013f24680a791e404fc4ea027e285216f0d213888fc4aa429e00000000014b60ecf39c447c4ca421ea65210f13290878908000000006bff5fffeaf014f313290878994843c49a427e485014f31329087893484fc49a427e265210f34290b780000000061f72f46e0f111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,2),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,2),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed2 : checkOwnerSeed 39 2 = true :=
  Free.cover_seed r39 (by decide) top2

set_option maxHeartbeats 0 in
abbrev top3 : Free.Cover 39 (Cert.seedSt 39 3) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,3),(2,38)] 0 0 8 0x269210f080000000070ffbf1fe6f81278421e421013f252809f89a4843c4d2421e27d013f000000001c7fc7f1fbbe223e1800000000a2fbffed65f026f1349087928485fc014f208809f9204857c4da02fe481013f24a808789a4843c94242fe281215f12c90a7a22485bc000000007577bac3e61888f842fe1000000000abffff7f75f026f134908784000000003bd9fffffd3c09bcd1242de421013f25090bf89a4843c4d2421e269210f13490879244043c94242fe269210f080000000077fe3effc2d812789a4843d10242be000000002a9bc5d8d13c447c3000000001d3ffdebfe3e04de281215f0857c94242fe0087a9a4843c94a029e401014f24280a789a4843c51242de000000003acd9b7be67c447c4b2429e10af9084053c210f210809f89a4843c4fa027e10000000006bfbdfdefcf021f13490878000000006bbc7faedcf111f30043c832029e26d011f12c90a789a4843c0000000015ff3ff7bab888f9840000000003fedff6ff2c087d022027e495014f124490b789a4047c51242de259214f14490b78000000000bff76a7e53111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,3),(2,38)] 0 8 14 0x1a8485fc4d2421e269210f210809f925404fc91a029e489014f313490879800000000eb777b87dd7111f13490878a04857c51242de421013f25290a7889f404fc94242fe269210f00000000197eedbd3f9e223e1000000000e9dfbf39f5f024f13490879064053c822027e495010f25090bf9a04857c4d2421e289216f13490878964853cd1242de000000003af7ddf8591c447c4d2421e269210f080000000062bf4d57689812789a4843cd1242de0800000000efdffbdefdb026f134908799254053c8ea023e00879a0a529109f89a4843cd1242de269210f33a88a78000000000b4f7e8e38b111f0c00000000377fffbcbe1913789a4843c2000000001163f6ffe68624de689216f0857c94242fea69210f20280879294053c4a202fe47d013f24080a780000000061b72de77df111f1349087894484fc50242be269210f0843c013f13490879294053d54a021e1000000000eaffff5fbdf024f334490b7a0a529109f80000000063f62e6eadf111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,3),(2,38)] 0 14 22 0x1844453c10000000001bc3686f09e043e405010f30888a79844453cc22229e08a7800000000080000001031000000001cbdf4ff3d3e04fe22008788f445fcc0202be695114f134a88a7800000000ef7ae9edfcf017f431680a789804457ccea425e008789894c5bc0000000037fcfe4b7ef80bf9a54453cd2a229e269210f080000000047ce7f73fa9890f9a54453c4d2421e495114f24a88a7925404fc912029e485014f34a88a789a4843cd1242de695114f0000000019668f59ea3e223e691114f34490b78229e4a1217f005fcc4ccd2421e691114f3000000000c7eafadbf96223e675211f13490879a34453cd1242de41d014f005bc91a229e695010f24688a789a4843d10242be68d114f300000000196bcff0f636223e689216f085bcd1242de689114f005bc92a029e269210f040000000077eef7e7fed81379224453cd1242de689216f34488a79a8485fcd12229e689114f3000000001d4befc84c2e223ea85114f34490b789a4843c90a229e10af9214453cc22021e0800000000c7af5ead78f022f080000000054cec67732b890f9214453c922029e269210f35090bf80000000043b93d2efdf111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,3),(2,38)] 0 22 30 0xc5220000000038fdef9fbd7c093c482423e10af8021e241211f25280a79004053c017f13490879a2485bc00000000759b36f7cef888f88b4453cc5a229e62d114f31288af9854443cc4a22be22415110f21288af8854443c4c4a22be679015f33680af98b4453cc4a22be000000003392e6c86f2c05fcc42229e10af8421e421114f21088a79084453cc42229e269210f000000001d778ff5dbbe223e10879a8485fc210f0843c832029e10879a54043cc3a229e689216f0843cd1242de0000000022df9fbbd87c447c217f30c88a79864453cc216f25090bf984404fc92a029e675011f20c88a79a44043cc32229e08a789a4843cc32229e619114f300000000105beed4f426223e269210f128909f8854453c010f20a88a79294053c82a229e481013f20a88a79054453cd1242de415114f000000000c7fc5d99bbe223e269210f20888a79044453c4d2421e4a5014f124280a78964853c0000000035ff86f7fe7888f9a94853ccc82423e429013f0843c842027e227d013f35090bf9800000000e3f46dedfdb111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,3),(2,38)] 0 30 35 0x3000000000ddfffef3f8644de269210f0800000000755ff7f6fab8137842de10af842de669210f005fc216f12880bf91f404fc017f000000000c16e5bcffbe223e269210f08000000006487643b20d890f989a4843c94a029e26a5010f24490b78029e269210f1349087a0a529109f8000000006b7f2c6eb9f111f0857c2000000001c37efc7fdbe049e1087908404fc2521e023f0857c215f0857c0000000071df1fc7fef888f840000000012c6ffbfa70c49bc4d2421e4a1217f20c80a7904404fc90242be26d017f240809f8027e269210f25090bf8a04857c4b2429e889216f000000001d59eeb0fb86223e10bf84000000002afbffdfdd7c09bc4d2421e11d050137908404fc94242fe269210f134908789a4843c4d2421e491010f34090af89a4843c2000000001dfd8fbff1b6049e269210f34090af800000000aa6f17634cf111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,3),(2,38)] 0 35 77 0x12c90a789a4843c4d2421e221010f20e80a79064053c902027e27d013f13490878964853c4b2429e259214f00000000096bcff8f606223ea89216f085bd51242de10bf9064053c217f244809f86000000002814cd78290c083c922021e281215f085fc4d2421e10bf89a4843c50242be000000002a97df98984c447c4b2429e269210f113a42211f0857c85a027e411010f2189000000000ceff77fbbdb021f0800000000627fd3fe9ed810f892405fc922029e269210f080000000044cee677329810fa28485fc0000000021dc9e977ed888f894484fc50242be251213f210809f9294853c44fa027e251213f128909f800000000c3f76dedfcf111f13490879064053c822027e495010f25090bf928485fc4d2421e689216f13490878964853c4b2429e000000003af7ddf8d91c447c4d2421e269210f080000000062bf4d57e89812789a4843cd1242de8012000000001dbbff7bffb604de269210f324a80a791d4047c010f3080000000002162c58b07811789a4843c51242de269210f34490b7800000000094f7e8f38b111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,3),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,3),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed3 : checkOwnerSeed 39 3 = true :=
  Free.cover_seed r39 (by decide) top3

set_option maxHeartbeats 0 in
abbrev top4 : Free.Cover 39 (Cert.seedSt 39 4) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,4),(2,38)] 0 0 9 0x26d210f12a909f9a3485bc20000000035adfef5b75e049e10af89b4843c4da421e26d210f0053c017f25290bfaa94043c902027e255213f12a909f800000001c124f6dd3bf111f1369087889e23108f89b4843c84a027e259017f12a909f921404fc902027e26d210f12a909f9a3485bc4aa427e255213f0000000034f7d5f21b5e223e26d210f0cf118887c4aa427e10b79a3485bc30000000039f3dffff56604de4a5217f242809f9224053c51a42de28d216f3000000003437ddf37d56223e25d214f120809fa14857c4aa427e285215f1369087909404fc862023e2255213f0043c4aa427e60000000038f59cf7dcbc447c4da421e26d210f12e90a788d405fc010f13690879174853c42000000000deb7f5bfa1e043e481013f000000001cfc4e5bff3e223e26d210f136908789b4843c47a02de6485013f324280a7895484fc4da421e0000000019babfe3fa9c447c4da421e425013f084fc8ba429e489014f136908780000000027fef79fbb7111f136908789b4843cc4aa427e255213f3138809f80000000003fef9ddfbb111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,4),(2,38)] 0 9 15 0x9b4843c20000000021cf1e78f346243e1000000001c7fffbaffbf120f0453cd0a229e645211f0800000000367cf9f3e5d81178021e26d210f34288a79214453c4aa427e26d210f25290bf895484fcc00000000c3a45da5ddd888f8974853c4aa400000000696bf5b5fadc48fc94a42fe10af89b4843c010f20e80a7895484fc82a029e401014f240809f8a14857c20000000014a952a44a16045e0000000038dd0f755efc447c217f12a909f895484fc4da421e26d210f212809f896405fcc90a029e255213f1369087895484fc4da421e67d114f0000000024ddd7f95476223e10bf860000000031fdfc676efc49bc013f212809f895484fc8f2423e489014f13690878a14857c4aa427e0000000059feafd36afc447c2000000002cef1d9dc336049e255213f13690879094053c210f212809f923485bc4010f44290af8a14857c00000000f3f03bea7df888f89b4843c4aa427e68d216f12a909f9004053c4da421e285215f12a909f9800000001e3befddf637111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,4),(2,38)] 0 15 22 0x4da421e0800000000c5afd0b5fb3024f34290af8427e12805092798b404fcc3a029e109f9a24053cd4a42fe6609114f00000000346d56fb7f56223e805114f136908789b4843c4aa427e425013f13690879a214857c00000000e1fe3deff9f888f89b4843c216f30088a7895484fcc02229e6401114f330088a79804453cd1a42de66000000007972bf54fe4c447c52a229e10000000016fdb7edbf23121f12a909f8229e495114f20e80a79254453c4aa427e401014f240809f9254453c4aa427e26d210f24a88a780000000043fe5cc97bf111f085fcd22229e691114f085bcd22229e691114f12a909f9834043c4aa02fe259017f24888a79244453c90a029e26d210f33c908f9a44453c4aa427e26d210f12a909f800000001259a2f4338f111f34688a79a34453cd1a229e48d114f24688a79a3405bc4da421e00b79a3485bc4da421e68d114f34688a7800000001a7fea71ebab111f34488a79895484fc210f24488a78895484fcd12229e689114f44290af800000001c7ecf6d9dbf111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,4),(2,38)] 0 22 29 0x136908789b4843cc4a229e28d216f20e80a79094453c94a42fe210000000016edbf6dfb2f121f240809f800000000e7e272dffbf111f0843c216f0843c210f0843c842229e6421114f21088a79084453c902027e10879084453cc210f000000003c991fa1fd4e223e21d114f20e88a79074453c213f33c908f9a1404fc912029e41d114f13690878874453c00000000f37f6b8f55f888f9864453cc32229e26d210f312a909f9064453c832229e26d210f300000000387fcf3bbf5e223e615114f30a88a79854453c4aa427e415114f30a88a789b4843cc2a229e255213f20a88a7896405fc82a229e645016f12a909f9854453c4da421e255213f000000000c0fc799ab3e223ea85215f35488a79aa4453c4da421e6a9114f20e80a789b4843c952229e2401014f12a909f802de6a9114f1369087800000000c6fa50d9fbf111f085fcc216f136908789b4843cc1a021e00bf895484fc90a027e481013f12a909f89b4843c4da421e255213f1369087980000000164beae9e83b111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,4),(2,38)] 0 29 34 0x42be255213f34690b784000000006b5bfdeb7ebc093c4da421e10af89b4843c010f20e80a7929485fcd4a021e481013f0857c4aa427e0000000070493db75efc447c4da421e100000000042921490a0b121f212809f896405fc4aa427e485013f004fc4da421e255213f14690b7895484fc4da421e255213f0000000034f7d5f21b5e223e26d210f0cf118887c4aa427e10b7929485fc4aa2000000007af7bdfff4fc09bc94a42fe485013f24480a78a3485bc51a42de6000000006867bbe6feac447cc5a229e241013f4290af895484fc48a423e26d210f212809f90c4047c44aa427e0087895484fcc0000000071e339efbd7888f990444bcc5222be619110f30088b790a4457c4472029e2429115f21888a792a4057c90222fe429115f0400000000f3bbff77fdf812f8294d4043e631114f120c888798c4453c115f10c8887980445bc482225e629115f10c888780000000026548ac068b017f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,4),(2,38)] 0 34 41 0x4aa427e6255213f0843c84a027e2a8d013f24480a7895484fd51a42de885215f0000000030fd9edb3b66223e255213f136908789b4843c852029e26d210f0043c20000000038efdfdffd5604de4a9014f125290bf8021e255213f1369087895484fc4da421e26d210f0000000030fc1ae35676223e10bf895484fc4da421e26d210f212809f896405fcc010f12a909f89b4843c4aa427e26d210f12a909f80000000126eebfcea3b111f085fc300000000346ff6f9ec5e24de42d013f212809f895484fc8f2423e489014f13690878a14857c4aa427e0000000058feafd3eafc447c200000000142850a14206245e255213f1369087842de1087909404fc216f10043d10a42be685215f000000003cbc0efabf7e223e68d216f085fc4924000000007989febffa1c49bc4aa427e255213f44290af89b4843c802029e401013f1369087929485fc94a42fe26d210f14690b780000000060defd5f787111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,4),(2,38)] 0 41 77 0x85fc4da421e255213f085bc4da421e239013f12e90a78895405fc4b202fe4a5014f24880a78a0404fc90a029e25d214f0800000000777fbbfddc1810f895484fc4aa427e0000000009668bd0ce0c447c50a42be255213f112809f842fe10bf89f405fc4da421e485013f24480a7842fe10bf80000000127fea71eba3111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,4),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)) (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,4),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed4 : checkOwnerSeed 39 4 = true :=
  Free.cover_seed r39 (by decide) top4

set_option maxHeartbeats 0 in
abbrev top5 : Free.Cover 39 (Cert.seedSt 39 5) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,5),(2,38)] 0 0 9 0x4b2427e0087a0a404fc83a029e271210f24880a7921404fc00000001e7fc7f1fdbf888f8984853cd2242de271210f0857c95242fe271210f21080a78400000000fbff9beff5fc09fc44e2421e495014f005fd15242fe0000000053b93d2ef5fc447c52242de4a9217f25490bf89c4843c852027e4a1013f208809f9204047c2000000005dbefdf7ecbe043e4a9217f14490af8a4485bc51242be6261214f000000007da5bab5ac1e223e271210f13090a789c4843c5224000000006adfffffdcbc09bc4e2421e62271210f13080bf986000000006bdfbf7e7cfc88bc4e2421e291216f138908798000000006d3dfa3ce2b111f13090a798991e404fc0000000067fefbdbfaf888f89c4843c4b2427e429013f0853c8c2429e6479013f23090a78984853c0000000007feddd9fb5888f89c4843c472023e409014f24a80a79184853c91a029e271210f13890878a4485bc0000000015fefb0ffa3888f8984853c842029e889215f138908780000000007fdffbfd7b111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,5),(2,38)] 0 9 15 0x42de691216f138908789c4843c95a021e00bf9274043c017f34490af89c4843cd1242be271210f1389087989c4843cc00000001f4befcc4c29888f89c4843c51242be271210f13890878421e629013f1242809f98000000038fd1f7b7f6f111f34890b78a24857c215f25490bf88b404fc4e2421e489215f124680a789c4843cd2242de600000000eb366dee9ddc447cd2242de429013f14490af8a1404fc95242fe691216f34890b789c4843c4c2429e261214f000000007defbbf1b23e223e691216f14890b789c4843c95242fe421014f138908791f4847c2000000006ddbb76edcbe045e271210f240809f89c4843c95242fe291216f30000000065fabbc2cabe223e10bf8400000000807d03e81d0c487c4e2421e10b792a485fc200000000503e81f40ea6243e1000000001e3e7cf9f367022f256808789c4843c93a021e491216f13890879a4485bc4e2421e4a9217f34890b798000000024b7dda9e04f111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,5),(2,38)] 0 15 22 0x1a4485bcd2242de691216f24490af98a404fc95242fe685013f25490bf89c4843d11242be691216f3000000006daf3ee3d8de223e69d114f21080a79834043c48a02fe411013f13890879984853ccc2429e000000007bff2ceffcec447c114f13890879804453cd1242be271210f25490bf89c4843cc02229e69d010f33c80b79a24857cc02229e601114f30088a79a24857cc02229e600000000ba6f17634ccc447cd2a229e691216f24a88a792b4853c492a229e67d211f13890879a54453c00000001b7eedb5bf9b888f9a24857c4e2421e691114f0857c922229e271210f34490af9244453c210f214809f9244453c4e2421e491114f24a80a79234053c4e2421e1000000001ef6f7b7bd3f121f0000000061c815c67efe223e271210f14688a789c4843c91a229e429013f24688a79a24857c91a229e271210f14688a79984853cc0000000136fcfddec39888f9a24453cd12229e10af9084053cc1a021e489114f208809f9224453cd12229e271210f040000000197ffffef2bf8137800000003a6fcb39af7f111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,5),(2,38)] 0 22 29 0x210f31288a792a485fcd2242de62610878421e660000000073f47dedfc9c447c4e2421e271210f12c909f98b404fc842229e271210f34890b79234053c842229e691216f34890b78884453c00000000c7fcdd99bbd888f9874453cc3a229e611010f20e88a79074453c2000000005cffdbdffe7e049e41d114f005bc4e2421e4a9217f30e88a79874453cd2242de00000000faef3587dc3c447c4e2421e6a9217f21080a79064453c832229e271210f3000000006cffaff7bee6223e691216f35688a79aa485fcd5a229e4a9217f25688a789c4843c4e2421e00bf9ab4453cd2242de6ad114f35690a78400000000f9afed7f49fc487cd5a229e271210f44490af800000002e93d9d0e52f111f1389087842be271210f0843cc52027e6a5010f242809f8400000000fadfd6feb5fc487c4e2421e00000000ebbc77aeddfc447c2000000000dbe7df3ee06243e271210f34890b7842be691216f138908792a485fc95a429e268d014f34480a79800000001c6dca79ff77111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,5),(2,38)] 0 29 35 0x85fc2000000006c1c44b770c624be271210f085bc95242fe1800000003e6fd7bffe7f026f0800000000f173e7cf9b38117842be271210f24e8087924485bc215f0857c215f0857c52242de600000000929f76a7a13c447c4b2427e0087a8a404fc83a029e271210f24880a78027e00000000f3de3f8ffdfc447c46a229e689215f1389087842be4a9217f13890879084053c2000000007df7cdf7fefe04fe2271210f24a80a79234053cd5242fe0000000053a93d2efdfc447cd2242de249211f124908f89c4843c852027e271210f208809f9aa4043c2000000005dbafdf7eebe043e249211f124908f8924847c51242be6261214f000000007da1bab5ae1e223e264d315f31a88a7981445bc4010f1110400000001f737e7fcfb9810f9004057c4485a22be228d010f005bc4da02be2235114f0000000031ec31a462de02fe629114f138908798a4453c4e2421e0800000003eb67fd6df7b024f138908799ab4043c4e2421e661017f308000000003060c182021891789c4843c52242de271210f138908798000000006d35fa3ce2b111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,5),(2,38)] 0 35 42 0x138908789c4843c91242be429013f13890879234053d11242bea91216f1389087aa4485bc0000000136fcfddec31888f89c4843c4b2427e271210f0843c842029e80d010f12280bf89c4843c014f354890b78600000000aa77ffff6ccc89bc00000000c7ec5cdddb9888f842de259213f1389087896484fc95a021e271210f0043c47202de259213f12c909f89c4843c4b2427e271210f12c909f9896484fc00000001e4befcc4c29888f9a4485bc51242be10af92a485fc45a027e271210f24490af89234053c4e2421e291216f300000000749b36f7ceee223e10b790a404fc51242be285013f085bc216f085bc216f1389087842de10b7800000003eb7ddf8d91f111f1389087a224857c95242fe10000000036d9fefb3f5f024f13890878a4485bc842029e245017f1389087904404fc80a027e491216f138908792a485fc4e2421e100000000264c9932644b022f3138908780000000365859635757111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,5),(2,38)] 0 42 77 0x138908790e404fd452027e00a788a1404fc95242fe000000005bf76dedfc0c447c217f085fc51242be10af8a24857c217f20e808790a4053c217f214809f924485bc4e2421e10bf842fe10bf9234053c217f0c0000000174effffcf8191378000000020e40ae33f43111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,5),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)) (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,5),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed5 : checkOwnerSeed 39 5 = true :=
  Free.cover_seed r39 (by decide) top5

set_option maxHeartbeats 0 in
abbrev top6 : Free.Cover 39 (Cert.seedSt 39 6) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,6),(2,38)] 0 0 3 0x13a9087860000000001ec5def4b8c09bc216f24a90b7842be88d215f13290a7a25485bc3000000000cdbf5fffd9e44de275210f13290a79094053c8ca429e4a1213f23290a7889254053c4d202de495216f23290a79194853d11a42be265214f44690af89d4843d11a42be25d213f34a90b78000000000001c24a063111f13e98000000000fd7bedeaf3026f12e909f84000000000a7fff7ff8dc09bc4ba427e25d213f126908f897484fc20000000005feffffe4ee04fe00bf925485bc017f0053c017f004fc92a42de409014f005fc8ba427e00bf802fe465214f005fc4da023e00bf89c404fc4ba427e895216f13a90879194853c4ea421e00000000010400020a9c447c4ea421e28d215f13a9087897484fc4ba427e25d213f122626014f21080a79054053c013f23290a79194853c4ea421e489013f123290a789a4047c8ea027e465214f44a90b78994853c4ca429e10000000000ebbffffed3026f13290a78000000000311851340b111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,6),(2,38)] 0 3 5 0x2234857c4ca429e226c9c60000000063ff3f7f922c09fc4ea421e265214f0c00000000b67efdfbf5f9117a25485bc4ca429e24d211f13a90878421e42d013f214809f8429e805010f25480a788a234857c4ca429e491014f442809f89d4843c4ca429ea2a0bc427e265214f13290a78984c00000000e7f5d7ffd5f81378994853c3000000003d59ef6ffc3604de2893000000001c9fb5dffd3e44de265214f0000000008042202202e223e275210f13a90878600000000335be77ffb2c09fc216f44a90b7842be88d215f13290a7a25485bc2000000001dfbbd7f7db604de275210f13290a79094053c8ca429e4a1013f25280a7904404fc92a027e495014f0c0000000077f7ff9ef6f81379224053c90a029e265214f14690af8994853d11a42be275210f13298a7a34857c4ea421e25d213f34a90b78000000000001c24a043111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,6),(2,38)] 0 5 8 0x600000000f9fbf7efd00c08fc56222fe8269115f0400000003e7f7f6fee75813f900405fc4d222be24b1117f12080a78884043c100000000f1ddfe7bb9ce04be00878892c445fc4445542021e4b1117f10c0000000171af35e6a4d810f9204057c444a62de00b789f4043c4d222be0aa2f012f910984453c000000010020390200580bf8a34857d15a42fe1800000003a76ff57f663226f112222300000000611feb6fc43604de24130000000078dfe5f7f4be44de1800000003e1f1deffe3f226f25690bf8994853c4ca429e1000000003cfbfbfffa77026f0800000001f3a3fdd1f2f811f92b485fd15a42fe1800000001effb7dfbe7f026f21080a79074053c25422023f25680a7928404fd11a42be4ad217f23290a789d4843c95a42fe1a201011f8a74043c010f0800000001b6befff771781378400000000f3ff9ffcf9ec087c4ea421e275210f13290a78400000000d176abb559ac087c4ea421e1000000003effffe4fc7f026f44a90b789d4843cd1a42be25d213f13290a780000000080000000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,6),(2,38)] 0 8 12 0x49a62bea89110f1448887898404bc016f23c88af89c4453c1000000007cfcefdf9dfe04be208000000076efdfbf5eff023f2448887889c4453c48f222be6a1116f23c88af89c4453c912221e2271114f33c88af99e4457ccf222be00000001914a3c23229c05fc4da229e225316f14e88b789d4457c450a221e2a85110f33a88af8a14443cc62029e22285110f24288879004057c8ea22be285110f55480b7899d4457c44da229e675115f542888789b4453c8000000011029e47220580bf8954c53c116f13888af90904043c300000000fc3fb6afe9fe24de271115f10443cc72029e271115f21080af89004057c902221e2271115f13888af822fe08b7891f4043c116f13888af89a4453c316f12680af800000000860df8110c3017f4113e88878904043c016f13688af802de27d110f31c80af89b4457c84a02be2205010f23688af91b4457c44942021e27d110f113688af89f4443c44da22be265114f0c0000000035fbf7efd73891f800000001406b0362a0f017f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,6),(2,38)] 0 12 17 0x153a221e685114f25688bf9a34457cd3a221e68d115f34688af9234457c444453a221e68d115f24e888789a34457cd3a221e68d115f00000000e84eb3a1d49e02fe225316f0443cd6222de088789224457c110f1125880af8221e088789004057c92202be2281114f146808789224457c110f10443c110f00000000906f24a120de02fe223d310f35688b7a0200000001fafbffdb7bfc097c44482a021e421015f10e8800000007af7efdebc7f023f124288af888600000001f8ffff9bfbfc097cd0a22be495110f135688b78a04043cd5a22de271010f34288af99f4453c0000000114b8526221780bf909e4453c4f2229e679114f11080b7802de222705c229e679114f21280af899e4453c4c0a021e224a1010f14888878a44443cd0222be26d015f33c88a79a04457c92222fe0000000091580d9522bc05fc4ea229e00b789d4453c44ca225e24d012f0457c4ca225e08a78891f4457c480a021e401010f11123288978600000001abf7f5febabc497c8fa22be2665112f33e88af80000000546801a3aad3017f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,6),(2,38)] 0 17 23 0x21934c57cc7a621e605317f132080a798e4053c480a021e401010f11134080af8200000001782f81f0ba1c087c016f13e808782a8bc04be60d115f30a88a78000000030d5b88f62ab017f55888879844453cc22229e4ad117f005bcc0a62fe24b1015f30888a79844453cc22229e2611114f130888a79844453d50a22fe46a1115f30488af800000005255f623a4ab017f34e88afaab4443cd5a221e261d112f04000000006063011810d8117822fe4ad110f1130080af9244057c44d5a221e208bf9000000002c7679115aef017f34888a78200000001bb767d7bf30c08fc115f34088979804457c4552221e421015f240889789804457c4451a021e2601115f30088af9804457c0000000261b618fcd3780bf822fe695115f34a88af888405bcd4a221e695115f124a88af89284053c494a221e495115f30298bf89a54457c4d4a221e00000000a9be15915b7c05fcd12229e279117f34888af98e4043c117f32080a79a44457cd2222be26d117f0043c4d2222be222279117f34888af8848804249e18bf90000000064603ed5cac3017f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,6),(2,38)] 0 23 29 0xc7a225e221016f31a80af9894457cc5a229e22415110f11130a8887891445fcc4a22be625115f10a88878914447c00000003b3c88ad767980bf98a4453d0c4222be64d315f30298bf89904053c4c4222be0087889084457cd0202be2621115f005bcc4222be629114f10888879884457cc4222be0000000089455ded128c05fcc3a22be64d315f1228087909445fc016f306888789874457c4483a22be411014f110688878a9e445fcd5a229e61d115f30688879894453c0000000312c953b635980bfa824443cc12221e2209110f0c00000001e3d7af5eb57891f9ac4457c483a02be6b1115f0400000003e7f7bdfef7b812f9004057c5412221e609110f204888780000000783e469bf27f017f2130298bf8200000001eaef677bbbdc08bc4100000000f9f7e7dfbd7e047e20800000007af7ebdfbc7f023f040000000216f0d787b43811788200000000ab556aabd15c08bc440a221e405110f30288878814443cd5a22be615115f12498bf800000003c1b6ac37837017f2211e98879894c5bd542229e6a1114f31a80af89a84453c4100000000f9f7cbdfbd7e047e401110f20088879a84453cd42229e2225316f130888af80000000486bd9c692d7017f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,6),(2,38)] 0 29 33 0x1000000007cf5fbf7ec06047e464d112f420080bf8200000001f2edfedfbbdc097c444a221e24d112f21a88af8021e22401010f155080878200000000f9ebe5efdbbc08fc4015f13280978893444bc4e2021e24d112f112688978894443c46a22be0000000018055784380c05fc492225e8639114f12698af82605c045e00b78200000000fbd7fbff7bec087c86222be421110f25880af890c4457c480a62fe22609116f0453c442221e2239114f31888af88e4453c30000000005fbfaff7d5e24be239114f0000000014ab8b002d5602fe41800000004efefff7fe83122f50e8887908c4043c100000000e5dd3ef9f5ce045e62d115f31688af98c4053c444485a22be6a5010f0043cc6a229e61d110f110e888790b4457c4449018c5fc4d2021e62d115f11688af8000000022c4552c448b017f0443c8482021e088788221e601116f31888a79084057c110f10400000003b7f3f7fef6f812f9aa4043c100000000fc7effcffdfe04be429115f31488af88221e27d010f14280b78221e08b780000000644c58ccca9b017f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,6),(2,38)] 0 33 35 0x934c57c48a229e245010f13288bf9014c5fc487a22be2415010f21688879014c5fc487a22be22401015f1168887885445bc4100000000151a0b9d05ce049e00b789c4043d42a22de418bf80000000620b281ac617017f13a908799d4843cc3a600000001b9d7ffff730c89bc4ea421e275210f51100000000e0004001c80660000000023dd7ffc4bec09bc51a42be1000000007637fec7fedb024f0800000001f69ffbf3f5b81378400000001fb9fff7ffb3c09bc200000000fde7fd7bfdce04de4ad217f13a908784000000019941eb3283dc083c300000000fdef3fdffdde04de811010f25690bf92c4853c200000000f5ebd7af5cbe045e4a1213f41c80bf904404fc8ea421e481011f0800000003f31fff6bf7f812786000000013bd9ffcffa7c087c013f0800000003e7bddfefc7f813789d4843c200000000fda4fff69dfe049e100000000183264c99227022f13a90878a34857c4ea421e1000000005ae6d776bab7021f54a90b78a44c00000001f52ddbbff2d813786a0bc447e261200000000196243a8f48624de6265214f310 = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,6),(2,38)] 0 35 39 0x9d4843c217f11404e211f25690bf89d4843c44c878c00000003237fbdee66d89378a34857c95a42fe4ad217f1029800000005e56eb3ffaf3227f51505e213f124900000000763dfee7bedf024f13a90878400000001387cf9f3e3cc08bc84a029e251016f25890a78400000001e9d7af5eb97c08bc942427e48d215f085bc81a027e401014f0053c34402023f080000000343fa7fd3f69810f89d4843c216f11404e211f13a90000000040184a458233026f15690bf842de10b789d4843c51a42be1000000002a3bfffec65f027f085bc48260000000031ffdee3eb7c89bc4ca429e625d213f00000000000020000006223e245115f12698af902405fc300000000e05c4b89712e243e00b78914457c46a221e235110f12288af88200000001f8ffbfbff3fc097c96202be2445115f21a88879114457c46a221e245115f1112288af908d4443c46a221e235110f00000000380c49d4701e02fe08b782707c045e08b788904457d462221e08b789104457c430000000059ab7d6fadf6043e2231110f045bc80a229e491015f10043c116f144886117f045bc116f12088af80000000345c58016abb017f = true := by decide +kernel
  have h11 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,6),(2,38)] 0 39 41 0x225316f12e88a78600000001cbbf7efdf38c08fc300000000b1bdddeeed66045e21800000005abf7efdd8f3023f1188087a8f4c43c4ba229e24d012f21880af8894c5bc4496202be44d315f110057d54a021e22245110f13a80a78860000000069cfb9f73acc087c84da02be227c94025e40d117f51e98878954457c0000000000000040001900000000400096008203027f13a9087842fe1a027110f92b485fc4ea421e180000000787fff5ff6fb226f32080a7a34857c95a42fe4ad217f0c00000003c2befa7fb5d9137840000000071453ca29a4c08fc20000000079fbdfdefcf6043e275210f218809f90b404fc2582a023f25890a79014043c942427e48d215f208809f92b4043c4ea421e4ad217f24880a78a1404fc4ea421e4ad217f0800000001c7ffffebb7d81378600000001f1fffef2fbec89bc55a42fe295216f14a90b789d4843d11a42be24d30000000070edfeafecd644de265214f12498000000008eefe6deedb027f13a9087980000000000010000003111f = true := by decide +kernel
  have h12 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,6),(2,38)] 0 41 77 0x4c202be265115f12e80a78944053c49a62be2225316f224809789084057c495a02be255110f11121e988788954443c016f13288af89e4053c51a021e22265115f0000000010202400200640000000008260000100c09fc4c222be259015f12280878904043c49a62be0800000005eebfffd7e83025f2148087822fe44d315f21e988788600000001737bbbddda0c08bc44444117f045fc8ea22fe281014f113e80af8a7405bc452a02de291016f00000000000c0000000640000000041800484820c09fc846202de0800000002cf7bef7dec3021f12698af88904053c4100000000cdfdffbff586043e2223d310f1120a88bf888888914c5fc49a221e08b78889e2f18bf89f4043c300000000d47ecfd9f906043e225316f0000000000080004000640000000091421001220c09fc51222fe4225316f122808788934c57c48a02be00b78914053c47a621e225010f151e9887904445fc44444a62de2a8d014f124680af904445fc4f2029e2225316f1248887904445fc447a621e271010f12a98a789a4043c000000000001020000190000000000000c820003027f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,6),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))) (Cheap.HC.app (Cheap.HC.of h10) (Cheap.HC.app (Cheap.HC.of h11) (Cheap.HC.of h12))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,6),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed6 : checkOwnerSeed 39 6 = true :=
  Free.cover_seed r39 (by decide) top6

set_option maxHeartbeats 0 in
abbrev top7 : Free.Cover 39 (Cert.seedSt 39 7) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,7),(2,38)] 0 0 9 0x4f2421e10b789e4843c216f0800000007b1fbf73f4ef81279214047c52242be10b78a44857c96242fe10b799e4843c216f00000000b5beff1b9376223e10b78600000001c3a3f8f4730c093c216f0800000003f76f38ffe6d813791e4843c216f23490a7904404fc92a029e10b78400000001fb77ffeef3fc093c4f2421e269214f00000000e59e6ec7d97e223e291215f13c908789a4853c216f085bc216f24890af929404fc52242be10b78000000020fa7beffd5f111f0d0948887c4d2429e269214f085bd4f2421e10b78429e469214f085bc44aa02fe1000000001ebd7af5e997022f00000000347652cffb7e223e10b789e4843c20000000005f63fb1f98e043e1000000000afbff6ff5d7026f085bc0000000057ebff7fe6f888f89e4843cc4c2427e610b7842de10b78000000002ff7deff9a7111f085bc216f085bc492a029e10b79204053c4c2427ea79210f130909f8000000002ef7f2b68f7111f320680a798000000000ff7eeffdfb111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,7),(2,38)] 0 9 14 0x216f558900000000a8beebdf5973126f085bc4a2423e100000000defefbff5d7f024f25890bf842de421014f242808f842de495014f44890af842de679210f00000000f4ec3f1eb1fe223e691215f0d498888fc20000000169d3ad7a71a6049e10af842de251211f13c908789e4843c210f0400000007f7f9fffd2ff8127842de10b7a22405fc300000001b976eddb336e045e10b789e4843c216f33085bc00000006c502af59cab888f842dea79210f085bc100000001edd7f3fb9bae04de251211f23c908789e4843c017f25890bf89e4843c216f085bc4f2421e1000000000eff57cf1dbf126f13c9087800000007a675fe3989f111f13c9087842de10b7842de10b7842de610b7842de10b780000000fafe79afccef111f085bc300000000cdffbffdabc644dea79210f13c9087a8a931109f842de10b7842de4b1217f25a90a7842de4b1217f085bc4aa02fe691215f130909f80000000e0d269cfb5fb111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,7),(2,38)] 0 14 20 0xd2242be08a79004453d002229e401114f21280a79004453c216f34890af9004453c802229e10b7800000007a7b254fddff111f0c00000007d35fff7fe6989378229e695114f085bc216f085bc216f300000001f4febfcdbb7e223e279210f334888a784000000034afa7fd3f69c487cd22229e12c15011f9244453c216f24888a7898484fc0000000791faf33fef7888f842de10b799e4843cd2242bea79210f313c9087842de495014f085bccf2421e691215f085bc2000000004db27d93e09e243e679210f085bcc00000001d37af71c45d888f842de691215f35890bf92c485fc210f13c9087842de10b782000000027bf3ff97f4fc087c52242be10b7980000000d8fa75edbdd7111f13c908789e4843c216f085bc96242fe4b1217f25890bf8400000001fbb4ffda77ec08fc4f2421e255017f09100808fc216f44288a780000000e0ba7ee6f5ef111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,7),(2,38)] 0 20 26 0x400000002cbf6dfb6f58c487ccf2421e6291215f25890bf980000000f8ff76effddf111f085bc216f085bccf2421e10b784ac2c249e66ac2c229e291215f352909f842de6a5213f085bc216f33c90878427e000000030a69e2bef7bc447cd52229e180000000faef7dfffdd3126f085bc200000001dd3ef9f7cbbe243e10b78200000003932e54b972ec08bc216f33490a7842de891215f00000001b5debbcff93e223e261213f080000000587f7b4fee698927842de080000000feff3effe5ff024f33480b7842de10b78200000003f9fdfbbfb7fc093c4d2429e600000003cb7d793ff5bc447c216f33c9087842de10b7842de679210f34890af9842de10b784a014249e679210f0400000003a73e70e7ce981279980000000ba5f7e4ae1bb111f13c908798400000003b16fdab7e55c48fc200000001fdeeff7ddbfe049e4a5013f342908f904404fc216f342908f842de10b79980000000f2fb790fd5af111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,7),(2,38)] 0 26 32 0x10b788f4c00000004d7ebf9efc798907842de100000000feede71ffddb026f23c9087842de479210f208809f9254053c216f080000000755eaafd56eb810f89e4843c3000000007cebfffef9de44de269214f00000001e59a6ec7d97e223e10b78421e10878400000003633b99dcc6cc487c216f085bc92242be10878421e10b78a44857c210f30843c0000000607d3dc7beaf888f89e4843cc52229e10b7840000000188ec7763b31c487c4f2421e10b7842de10b7842de279210f085bc017f12a80bf84000000017af5ebd7a75c08bcd2242be10b7980000000e83a29667ddf111f11288a7842de10b799e4843c84a229e4b1217f21288a7842de10b799a4853cc00000006d6e9fe5fe6d888f98400000003fbfc7fff97fc093c216f085bcc42229e08a79980000000faff5fefe1b7111f085fcd6a229e10b799ac485fc216f0400000002f5eb57af4eb8117842de10b7842de685011f24a80a78400000003d37ebbe5d7ac487c216f35a90a79ad4453ccf2421e08a798000000092cf0f2a68ef111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,7),(2,38)] 0 32 37 0x42dea79210f085bc300000000bc45f72fb97e443e251211f23c9087842be495014f0857c4f2421e10b7842de279210f0c00000000b5fff5ff6df9137842be00000001e89d7f8ee27c447c4f2421e10b7842de10b7842de10b79842de10b7842de00000003eb79e6bf73bc447c216f0c00000003377efff6ef19137a9e4843c4f2421ea2a4c4427e10b7842de10b792c485fc96a429e10b792c485fc216f12a80bf8a44857c4c2427e000000038309a73ef7ec447c4f2421e10b789e4843c216f128908f8023e251211f085bc4a2423e251211f085bc4a2423e10b7800000005ad77f8dcdbb111f131a88af88d4457c44a221e635115f11288878600000003ebebfdfd77bc497cc1a22de435115f21080afa834043c44c7a229e2435115f21a88af8894443c44a221e235115f112888788f4453c116f11a88af80000000362a0d606c57017f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,7),(2,38)] 0 37 44 0x300000001b57c76b3fa0644de10b790c404fc44e202fe10b7842de10b780000000da7f5fe6dd83111f085bc300000001c57f7d3fda8644de1000000000a3468d1a143022f085bc4f2421e279210f13c9087842de210b7a84404fc4f2421e279210f085bc0000000550d95b75ee1888f842de10b7a9e4843c4c2427ea79210f313c9087842de495014f085bd4f2421e261213f085bc450948847c4f2421e10b780000000326f5ee788a3111f085bc56242fe279210f0843c016f085bc216f546809f8a44857c216f00000001b1f4ebdf7ba6223e279210f13c9087842de4b1217f25890bf92c485fc852029e279210f12a80bf8a2404fc216f085bd12242be0000000382e9fb9bd7ac447c216f13c90878944847c52242be24200000003f9fcffff97fc053c216f20080a7847454049e10b79244857c216f085bc4f2421e10b7980000000da7577c9653f111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,7),(2,38)] 0 44 77 0x4d2429e623d013f1252809f92a4053c013f24e80a7842de28d013f085bc216f00000000e5f6f21fa806223e291215f0c0000000594ffde7fe81911f8600000002b97efdfbf40c88bc217f218809f842fe10bf802de4a9014f0043c4aa02fe10b7800000003a7b256fdd03111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,7),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.of h8)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,7),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed7 : checkOwnerSeed 39 7 = true :=
  Free.cover_seed r39 (by decide) top7

set_option maxHeartbeats 0 in
abbrev top8 : Free.Cover 39 (Cert.seedSt 39 8) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,8),(2,38)] 0 0 10 0x4ca427e627d210f54a90af89f4843c96a42fe11c17012792d485fc4d202fe49d216f25a90bf89f4843cc0000000f1556bedd9f7888f89f4843c30000000141effafea3c644de295215f44a90af842bea7d210f13e908789f4843c4da429e00a792a404fc47a400000003fbffbf77a7fc09fc4da429e26d214f24e90b789b4853c0000000581b2becbcfb888f89b4853d53a42de89d216f13e9087927485bc8da429e481011f53e908789b4853d0fa421e265213f000000006dbd5fbda5de223e1a22b110f89b4853c4da429e401014f13690a78000000036deffdbfb7f111f13e908789b4853c216f11a9800000001877ffff73af226f54a90af9004053cc0000000023f7feffddd888f89f4843d0fa421e642d013f0853c802021e6495014f000000000dbd3b9ff7be223e265213f132909f899484fc4da429e265200000000042da316d18e047e46d214f116809f8429e10000000006fbbfddfaef021f24480a78000000000b61fddfbef111f13690a7989244053c91a029e46d214f44e90b7899484fc4da429e27d210f0000000005bdffa5c3ce223e26d214f13c4e111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,8),(2,38)] 0 10 14 0x13690a7a0a22b108f8a54857c200000003f5a1feb437d6249e1000000003ef67d7c79ef126f225a2e013f080000000df7fbfeebcff813f92d485fc4da429e26d214f34a90af80000000f4debfcf793f111f13690a7aa54857c4ca427e080000001f6dfb35faba3026f34a90af842be4b5217f25a90bf9254857c96a42fe4b5217f24e90b791f4843c92a029e4b5217f300000000c4e4bb9e77ee223e10bf89f4843c4fa421e495215f325a90bf927485bc96a42fe64b5217f0c0000000fe7e7bff6dfd913789f4843c200000002cd97f7fd932e24de4b5217f13e908789b4853cc0000000bb6d376b40b7888f8a54857c4fa421e4b5217f54a90afa254857cd3a42de431011f23e90879004053c96a42fe69d216f34e90b79a7485bc4da429e26d214f132909f80000001d6caf3da616f111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,8),(2,38)] 0 14 19 0xd2a229e695114f34a88a79a54453cd2a229e695215f34a88a79834043ccfa421e695114f34a88a799f4843ccc0000000c97a77c7f1dd888f9a54857cd2a42be69d216f13e908789f4843cd3a42de4b5217f34e90b792e4853c952027e4b5217f25a90bf9254053ccda429e0000000509bb571fefdc447c30000000121ef7ff267c644de10b792d485fccfa421e4b5217f33e908792d485fcd52021e47d210f33e90879a7485bcd3a42de67d210f34e90b799f4843cd1a229e610000000004f7ff7bebef120f332909f80000001f4deadc1426b111f08000000021590ec87441890f84000000010ac87643a20c487c210f1228800000016efaeff4d9f7026f21280a79004053c92a42be4b5217f13e9087999f4843cd12229e10000000000df3ef9f3cb121f00000003e5f97faba596223e10bf899484fc4fa421e27d210f34e90b7989f4843c8fa421e4b5217f334e90b798000000162ee5f5afaff111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,8),(2,38)] 0 19 25 0x1ab4453c44c95845bcd3a42de6b5217f33e908782000000077b7bcbdecefc087c952427e695215f54a90af99f4843cc0000000d83f79e6fdfd888f9aa4453c4fa421e12a0909278a54857cc1a021e4a9013f005bccfa421e495215f34e90b799f4843ccd3a42de000000065bfb947bcafc447c4fa421e100000000fe7dfa35fafb026f25a90bf82000000036bdb7adbe6dc087c25a2e023f25c90a792a404fc100000003fdfbfdbf77f6049e100000001beaff6d5fafb024f33e90879a54857c0000000fb3b4b6eddef888f999f4843cd12423e108f8600000006f9bbfdfb6ffc483cd12423e69d216f35680879aa4043cd3a42de100000001feb3ff76fb67126f35a90bf89f4843cd12423e66d214f34a90af980000001f68eee16c25f111f34e88a792d485fcd2a42be69d216f33e90879004053ccfa421e495215f34e90b799b4853ccfa421e600000007db2bfe4fa1fc447c114f0453ccfa421e601114f25a90bf99f4843c200000002ecf737bbb5de243e4a9213f33e9087980000001767657ddfbfb111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,8),(2,38)] 0 25 31 0x62d114f34a90af9094053c96a42fe401014f34a90af9a7485bcd2a42be26d214f3300000003edbd7da7b39e223e629114f34e90b7842de100000000fa667df33afb123f35a90bf92d485fcd2a42be47d210f20080a79980000001e46a7f9ffbbb111f31288a789f4843cc4a229e625114f31288a79094453c84a229e669d216f33e908798000000156be9dddf3f7111f0453cd72429e1aa33111f9ae4453cd72429e6b9114f35c90a79ae4453c1000000019941ab3283d6041e4b9114f080000000b76ecdbb74ed811792a404fcd72229e6ad010f040000000ff7eefefddfd81279ae4453cc0000000701b0b4efdfd888f840000000753febff5ee0c487c4fa421e67d210f33e908792d485fc96a42fe4b5217f554808799f4843ccfa421e695215f34e90b7927485bccfa421e100000001f0ff8ffc6be3121f34e90b79ad4453cccfa421e000000075b78b70303bc447c4fa421e4b5217f0800000007f7f5bb6fdff893792d485fcd52427e401014f34e90b79ad485fcd3a42de6109f80000001f6fae5dfd27b111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,8),(2,38)] 0 31 35 0x265213f312a908faa54857c4aa423e255211f25a90bf89a405fc93a42de255211f34e90b7980000001e2aad7dbbbef111f2211488878600000001ebcffe7fe3cc48bcc7222be229110f0c0000000af71febfd5fb810f8200000003f3cddfbf6efc08fc4c5202be220a4150117922404bc87222be611116f10888b788200000006f357bbbdcdec08bcc82229e229110f040000000077afdfbf4ef811f9088a4443c0000000a450aa9f48a180bf98d4453cc6a229e180000001a0f3fd7f53e3226f34a90af9a54857c215f33e908789f4843c4fa421e49d216f25c80a792a404fc100000003fdf3ffbf77f6049e4b5217f13e90879a7485bc4da429e00000002c0c95f65efdc447c210f31888a78421e49d216f0843c93a42de1000000017e7defeff9ff024f005fc96a42fe10879ad485fc210f0843cd6a42fe18000000066e93f59facf221f3132909f80000001b69cafd650cf111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,8),(2,38)] 0 35 41 0x414456211f0843c45010805fc84a029e00a79254857c96a42fe27d210f3132909f89b4853c0000000f97e5febe961888f842fe10b789f4843c216f085bcc4fa421e10b7842de610b798000000160ee5f5bfafb111f13690a7842be265213f130980000001365be26eb3c3120f0857c215f25a90bf842be4b5217f25a90bf842be47d210f0053c215f300000000c4e4bb9ef7ee223e10bf89f4843c4fa421e495215f325a90bf927485bc96a42fe64b5217f080000000920c90640125890f89f4843c93a42de180000001fcb9fef3eb73126f25a90bf89f4843c4da429e600000005da69bb5a05bc447c52a42be27d210f54a90afa254857cd3a42de431011f23e90879004053c96a42fe4b5217f13e90879a7485bc4da429e26d214f132909f80000001d6caf3da716f111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,8),(2,38)] 0 41 77 0x6445014f13e908790f4053c44800000007d7f7fbfec0180a789f405fc96a42fe49d014f55480878934c53c300000001fd69ffed3006049eab5217f13e908789b4853c00000007b47774b6001888f8600000005d9fb7bffa80c09bc217f21680878a54857c85a029e00a7842fe495215f085fc4da429e00000005db2bff4fa00c447c52a42be295215f13e908790e4053c85a029e429014f09113809bc4d202fe00a789f4843c00000009b3b2beefd81888faa54857c300000003a57efcefd706049ea35013f120a80a79224047c522027e27d210f54e90b7aa7485bc4fa421ea9d216f54e90b789b4853cc00000006b7f75a9c401888f8a54857c4ca427e27d210f13e9087899484fc4fa421e41d010f25c90a78027e265213f13e90879254053c0000000a1376ae7fde1888f842de4b5217f13e908792d485fd4fa421e4b5217f554808789f4843c4fa421ea9d216f54e90b789f4843c53a42de27d210f13e9087980000001f4deadc54263111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,8),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.of h8)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,8),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed8 : checkOwnerSeed 39 8 = true :=
  Free.cover_seed r39 (by decide) top8

set_option maxHeartbeats 0 in
abbrev top9 : Free.Cover 39 (Cert.seedSt 39 9) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,9),(2,38)] 0 0 11 0x215f1409087aa8485bd54242de4b9217f0857c300000007e9ebf6bccf5e04fe10af895405fc2480a023f0857c215f0857cc0000001c374fdcde3db888f8600000006abfdffedcf0c89bc502421e610af9204843cc0000000f37efddff9bf888f88f4c00000001141eb3282c19107842be10af842be10af980000000eefd7fbf75fb111f1409087842de10af89c4853d0b2423e10af842be281210f12880bf89c4853c4e2429eaa1216f0857c4e2429e00000001a275febb89ec447c3465a221f13890a7842bea81210f0857c214f0857c215f0857c20000000079f7ff7eeeee049e10000000036fffedff75b024f0000000059d94b3feefe223e610af84000000001bd4fea7d43c087c4e2429e20000000039f5feffdefc447c502421e495013f0857c502421e000000003bf7fefbdd7c447c4e2429e10af842be210af89a484fc0000000037eff1bfb77888f9842be22486c4000000000b488e1dda4c097c912029e271214f142242017f13890a78000000002fdfebda3f7111f0857c215f13680bf8000000000fdfdbff7fb111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,9),(2,38)] 0 11 16 0xd4242de10af8a04843c215f0800000002408912240898917840000000912244891024c08bc215f080000001e77efceedb9d812792b404fc215f0857c97242fe259016f0857c215f000000061cd3c579ef7e223e6a1216f0c0000001f17f56df4be1912f840000000893f44bfa05ec08fc215f0857c502421e4a1216f211100000006fdff7d7de7fe02fe10af842be4ad010f1409087980000002ec6cadbaf7bf111f1409087842be6a1216f256909f842be481210f30857c215f00000007ddf3cd7ee77e223e10af9a8485bc215f0857c2000000046d637b1b48de043e10afaab4043c97242fe271214f0857cc215f134909f800000036e75ff2fb363111f0c57c215f0857c215f35090b79204843c215f335090b79a8485bc2000000069474a3a50d2e243e1800000035effafffc7ff223f3333c88a7980000002ec7dfb2b86e3111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,9),(2,38)] 0 16 21 0x215f14e88a79a74453c215f0800000011f38ffc7fa3f890f842be2a1216f0857c215f25e90a792b404fc215f3588087842be10af800000038649a73ef7ef111f080000001967cf7e7bb21890f9804453c20000000779abffbee75e24de10af9804453cd5a021e401114f30088a79a8485bcd4242de601114f300000007dd79bf1b637e223e281210f3080000000304418220811891f840000000bf9b77fb6cffc093c97242fe10af842be481210f208809f840000000ed3ffdabfdb5c093cd4242de681210f33000000079ddbc85ead7e223e18af860000000639f7fb91cf0c897c215f0857c2000000028502142840a6245e10af92e485fc215f0857c215f005bc215f35090b78a04843cc0000000f66c3f1bb1fd888f842be180000003cab7fabbb743226f085bc215f0d1968887c502421e4b9217f4088087981405fc502421e10af8400000003ebf7638f5fbc097cd02421e100000001a4b6d2db616f123f33890a780000003ca3cdd8bb2ff111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,9),(2,38)] 0 21 26 0x18af8600000007bbfbdffdcf0c48fc511968847c215f3409087842be4bd214f0857c215f34090879a8485bc0000000f6764adfbbff888f9a8485bc200000006d4f7b7bdad86243e6a1216f3409087842be4b9217f080000001766dd9b76add81179ab4043c215f0857cccc0000001d75ea9dbdaeb888f8a04843c215f14090879844453d54242de6a1216f0857c215f256909f9a04843c017f0857cd4242de66a1216f3000000060dd3d87beaf6223e10af860000000e31bff99ccb0c49bcd1a423e1000000039c6dfe6732df126f0857cd1a423e6ad010f0857c4e2429e271214f0857c0000001b75ebb4ff93f888f9934c53c217f35088a7842be10af9a04843cc215f3409087842be10af9a04843c215f35090b7840000000ffadffd6f9ebc48fcd02421e6a1216f3080000000006fffbbdbfd890780000000e8bd7b1e22eb111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,9),(2,38)] 0 26 31 0x215f0c0000001f7777fefeae1890798b4453c200000000a140850a0426045e10af842be080000003fc7cfffff2fb026f25e90a7842be10af842be100000002feb6fdbfe5ff021f080000001fb7f7f6ffbed8127842be10af980000003a4e8a599f77f111f31488a7840000000dabed7f6bdb0c487c215f0857c300000005e538122f29ee44be10af984404fcd5a021e10af980000003ca7d7d3ff5bf111f35090b79af4453cd7242fe681210f0857c97a229e4b9217f0857cd7a229e10af9a04843cc0000001b374cbdf7baf888f862be10af842be10af84b844249e10af842be6ad010f0857c215f35090b79a04843c4d2427e00000005b9f778dcdbbc447c217f0857c215f30857cd4242de12d0f092792e485fc97242fe681210f0857c100000007f97fdf6fefee049e080000001de7dabefb77f024f35c90bf9a04843c200000007e57f0bf94fce043e100000001ca972e5ca173122f356909f99800000024e3c6ca9a3bb111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,9),(2,38)] 0 31 36 0x42be281210f55090b78964847c97242fe10af820000000f3b77e77edcec093c215f12a80bf8964847c215f0857c215f3000000070d93f737af6e223e18af842be10af89a484fc300000007d99fdfb72f86241e10af842be10af842be281210f0c00000017e76fbf6f9fd81379204843c200000005fddeffef6ff6047e4b9217f0857c215f0857c95a021e10af9204843c502421e10af8a04843cd02421e10af980000000402c2e0b276f111f0c0000001f17b56dfcbe1912f8a04843cc215f2409087980000003e6f5fbbff77f111f0c0000001f67dffedfbe18907842be10af8421eaad010f0857c210f0857ccc0000001f67cbfcdbb7d888f98c4453c502421e10b7842be1800000037ca177fbe71b225f22c908f842be281210f0857cd02421eaa1216f55090b78a04843c4da400000001fbf32bd7dbec49bc215f13890a780000001e89d7f8ee27b111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,9),(2,38)] 0 36 42 0x42be180000003c2b7fabfb743226f085bc215f080000000fb59bebdfbb18137a884043c97242fe811010f005fc502421e10af8400000003cbf7639f5f8c097c502421e18000000054ff2aff91632000000014400aa004506067e271214f000000078479bb1f65c6223e10b7842be10b7842be180000003fa7fd7fff6f3226f0800000012044891220498117842be100000003dafdfbffb773024f085bc215f0857c216f24e80a7842be10af800000030a69e2bef7b3111f14090879a8485bcd4242de4b9217f0857c215f0843c502421e100000001ecef7f7bf3db021f25e90a7842be10af92b4043d4559a884fd54242de10af980000003c0692d9bf7b3111f0857d54242de10af8400000008d8c6f63791bc087c215f206809f92e485fc4e2429e10af9842be269213f00000006dcebfe5fe6c6223e18af842be10af842beaa1216f2409087842be6aa1216f35090b7840000000fcafe57f29f9c087c502421e1800000035ebfafffc7ff223f33134909f980000002ec3dfb2b86e3111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,9),(2,38)] 0 42 77 0x42be24d314f126809f90c4053c4962029e49d014f0053c0000000b75ebbcff801888f842fe281210f085fc315f126809f9842be4a5013f085fc217f085fc215f55090b7860000000b7bfdbffe900c88fc217f00000001d17af73c4006223e10af888800000035edfefeff603213f1409087842be1000000037e7fefeff403024f0857c88a027e0087842be4bd014f1125080a7842be10af800000030649a73ef603111f14090878a04843c215f0857cc215f218808f9aa8485bc502421e6281210f000000075d2aef7fc006223e6269213f21880a78427e10af842be4a5014f004fc92a027e281210f1409087980000003ceede43f5683111f0c57c215f0857c86a029e10af92e485fc215f0857c215f24e80a7842beaa1216f140908780000001ecd87e3f63c3111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,9),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.of h8)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,9),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed9 : checkOwnerSeed 39 9 = true :=
  Free.cover_seed r39 (by decide) top9

set_option maxHeartbeats 0 in
abbrev top10 : Free.Cover 39 (Cert.seedSt 39 10) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,10),(2,38)] 0 0 11 0x217f15383e310f142908792f485fc2000000070c1c3870c1c6045e275214f44e90afaa9485bc94a42de4a5216f248908f84543c04de64bd217f25290b78a14843c4ea429eaa5216f313a90a7a214843ccc00000006f21da3c4259888f89d4853cc4ea429e475214f3142908789b484fc0000000af7dfbbef5ef888faa9485bc50a421e42b0dc427e4a5216f23a90a791d4853c4ea429e6000000027bededffb76c447c4ea429e285210f13a90a789d4853cc822027e275214f13a90a7800000000ef3ff7faebf111f13a90a7aa9485bc48ea429e4a5216f136909f9800000001efbff3bee6f111f136909f992a480000000057ffebff7d78127929485bc48ea429e26d213f23a90a78a14843cc00000000f3dfe3575db888fa274857c4da427e475214f20a80a79274857c0000000077c7dbff7ef888f89b484fc8ea429e475214f242908791d4853c200000000009414a08106243e26d213f000000000df5eeefdbce223e26d213f34056111f314056111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,10),(2,38)] 0 11 15 0x49a629e285210f3080000003fa7cff5f17eb812792f485fc94a42de4bd217f080000002ed5bb76e55bb811792c4043c97a42fe6a5216f35290b79274857c50a421e6255300000000ecdffefdddbe44de66000000197beed0e82bcc447c3586e223f136909f8a74857c50a421e4bd217f12c80bf840000000ffbfafdddbffc09bc50a421e0000000e7be7edddbffc447c30000000635fb1bfd0006447e285210f0d2178887c3586e223f0857c100000005fdf7faeb5fee04de4bd217f30680879214843d022027e4a5216f080000002f777deeed3dd8127840000000951ca8e5412ac487ccea429e26d213f0000000729f3d67b4bbe223e2a5c3c60000001e59be95fd320c89bc216f14290879214843c93a42be4a5216f208809faa9485bcd4a42de275214f33429087980000007d6fbad7ec0bf111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,10),(2,38)] 0 15 20 0xa14843c3000000039c7fe7bcdf06241e10b79a9485bcd0a421e4a5216f34e90af9214843c962021e4bd217f34e90af9a9485bcd0a421e69d215f34290879a9485bcd4a42de60000001b4beaec681afc447c50a421e64bd217f0843c20000000dfcb7bfd6d7fe049e285210f2429087840000001eebf7ddbebbbc093cd4a42de660000001d7b8ddd9fbf3c447d47a621e29d215f136909f8a14843c97a42fe10af92f485fc97a42fe49d215f1429087929485bc90a421e611013f142908799d4853cc20000000005fdbfeddf6e243e0000000663c1ddd7bd5c447d57a40000001533d77beb2e0c49bc20000000ad9e3bdf597d624de49d215f258809f9a9485bc20000000bf5dfbef5d7ee043e6a5216f330000000fbdf71ef7c7f6223e6a5216f35290b78934c00000011d4327a8648191278a14843d50a421e6a5216f12e908f8a14843cd4a42de6a5216f258909f92f485fc822027e285210f34488a79800000060ca3de6defcf111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,10),(2,38)] 0 20 25 0x30a88a7842de6a5216f25e90bf9a14843c97a42fe685210f44e90af820000001fabffe5ffbebc093cd4a42de6b1010f34290879a14843c20000000ff8ffc7fc1ff6243e6bd217f35290b79af485fccea429e6a5216f30000000fa4f550b441fe223e6a9114f35488a7842be6a5216f334290879834043cd0a421e691211f3136909f80000003dcb9ed7deedf111f52a989f92f485fd54a42de10af92f485fcd0a421e080000007fefafedfeff7026f25e90bf92f485fcd0a421e811013f55290b789d4853ccea429e60000000e7325e9df9d7c447c217f35088a79a74857c97a42fe080000005def9bb7f277f024f35290b79a14843c97a42fe6a5216f330000000bbda77af75df6223e8285210f34290879a14843c97a42fe685210f25e90bf98c4047c822027e6a5216f34290879a9485bcd3a42be675214f336909f80000003daf87735c777111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,10),(2,38)] 0 25 30 0x6c1114f36088a78a14843cd4a42de64bd217f080000001e36f1e78f3c7890f840000000f1b78fbc79e3c487cd62021e6bd217f36090a79a9485bcd82429e2270b440000000b2b04f959182c497cd7a42fe6a5216f342908798429e60000001379ecf12286dc447c50a421e26d213f0800000020911c122300189278421e69d215f35290b79a74857cd0a421e691011f34e90af9af485fc00000038f785cbbf7ff888f9af485fc5500000003ef37effff74188b79ac484fc215f34290879a14843c982429e12e110927984404fcd62427e685210f34290878400000002eb777bbb95dc487cc42229e109f80000003d8fa5735edd7111f35a88a79a9485bcc3a229e285210f35290b7a274857c25a1e124f33680b79a9485bcd7a42fe61d114f3300000008b5e7def75d6e223ea3d310f14290879a14843ccba423e6a5216f25e90bf904404fc2581a124f34290879a9485bccea429e6a5216f333a90a780000003de3be779c577111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,10),(2,38)] 0 30 35 0x85fcc7a229e285210f25e90bf840000000e183870e1838c08bcd3a42be6a5216f25290b798b03b10a79244847c22a1e026f335e90bf9a9485bc50a421e6a5216f35290b7989d4853d10a421e6600000013790ed1e232cc447c210f0843cc72229e639114f55290b78421e108798421e10878421e0000000c7bcf9db7bf7c447d0c6a229e69d215f31a88a78a14843c90a421e64d016f408809f8a14843d54a42de66a5216f3000000063df6e6cfdeb6223e631114f080000003dd3eedf76781890f98c4453c50a421e685210f35290b792f485fc97a42fe4bd217f25e90bf904404fc95a021e6a5216f3335290b798000000706f1ec3fa9b7111f14e90afaa74857cd3a42be4bd217f080000001eb572f5eb57b81179214843c822027e6bd217f55290b79980000007dada3f7aeeef111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,10),(2,38)] 0 35 39 0x249114f14290878400000003211908c8060c487cd3a42be10af860000001f59adec3ebb7c89bc97a42fe80d010f2429087a04404fc81a027e100000005ee6fbddde7bb024f0d2178887c8ea429e26d213f0000000728f3d67bcbbe223e1800000059ca1b7b42683124f085bc50a421e25d211f22e908f929485bc822027eaa5216f35290b789d4853cc4ba423e60000001f5aeeb5fb82fc447cc82229e825315f52088a79904453c30000000f6d95ffdf0a06241e180000007ce57bfdeaf03120f54e90afa274857c50a421e180000007fc1f7bbd6feb027f25e90bf92f485fc210f320880000003feda7ffb4fff024f080000003b76effef67dd8137840000000e3b71db8e9c7c087c20000000dfd3efffbdefe04de4b1213f242908792f485fc822027e485210f35290b7820000001ff257fedabfdc093cd4a42de275214f0800000000727ccfff76f8137998000000000804e26ef4b111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,10),(2,38)] 0 39 44 0x50a421e285210f0043c20000000fbcf7ffdedf06049e285210f142908788a00000007daffff7f6e83017f55290b7800000075ee37777ef83111f51e98878a74857c4da427e285210f14e90af842be4bd217f25e90bf9214843c90a421e4a5216f1429087a84404fc50a421e275214f0000000311e0eefbde86223e180000007c6deefaf8f83126f0800000027879f3e7c79181179274857c962027e10b78400000017cbbf7dfbaf8c087c216f085bcc0000003eb7dc7bdf1f1888fa09b484fc30000000db1e1fdfbc70624de29d215f25e90bf92f485fc97a42fe49d215f26080a792f485fc97a42fe4bd217f208809f8a14843d54a42de660000000e2a2cb9bbbacc447c49a629e10af9840000001fd3e7fafcbf4c093c97a42fe10af92f485fc20000000bb16eddbb56e6045e4b1010f25e90bf842be10af842be10af98954c00000003a37ffbff76d91379800000065cfbb43b0af3111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,10),(2,38)] 0 44 77 0x300000004b027913c8006443e10af9114053cc450a421e275214f0000000000040000000640000000f72e7bdf7800c487d4aa627e10bfaa9485bc215f085fc217f13080b7842fe10bf8a14843c013f085fc4ea429e000000067325eddf800c447c217f12698a7912404fc882027e00b7929485bc942027e009f92f485fc50a421e000000137b4ef5eeb00c447d0c47a027eac1010f55290b78027eaa5216f55290b78a14843c97a42fe285210f13a90a78a14843c0000001af7df9a99401888f8a14843c3000000083d45fa2fd006043e10b789b484fc86a029e285210f142908792f4043c010f25e90bf89b484fc50a421e26d213f14290878a14843c4da427e26d213f14290878000000692fabb1a0603111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,10),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,10),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed10 : checkOwnerSeed 39 10 = true :=
  Free.cover_seed r39 (by decide) top10

set_option maxHeartbeats 0 in
abbrev top11 : Free.Cover 39 (Cert.seedSt 39 11) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,11),(2,38)] 0 0 12 0x158242fe180000006a4ba461dcb03126f215a72213f0857c98242fe279214f144908790b03b00a79044043c912421e279214f56090bf9889c37109f89c484fc000000359336f7ce6dd888f8a24843c216f55490b7aa24843c4f2429e479214f25490b7aa24843c512421e279214f4449087a284857c512421e60000000e9bd5dbd317ec447c4f2600000006bbfbdc7d6c0c89bc512421e289210f45090af91e4853c8f2429e289210f244808f89e4853cccf2429e00000006bbdf61ff4fac447c4e2427e279214f144908786b4e4447e8a1215f3000000007de7fdffbbf6223e6aa9216f144908792a485bcc4e2427e271213f138909fa224843c00000001f7bf3776f5d888f842be289210f0853c93a027e411013f138909f9800000003af6fe7fdf3b111f55490b799034043c82a029e422000000003b7ff7ef7efc053cc4e2427e49d010f138909f89c484fc4e2427e6271213f0000000039efd1e73746223e271213f23c90a79088000000006fbfeff5fdf014f438909f9800000000ef77effdfd3111f320680a789e4853c0000000037bff7feff5888fa1c484fcc822029e660000000009dff3ff7fcc447d112421e889210f20a809f8000000000f7f6ffdffb111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,11),(2,38)] 0 12 17 0xac1217f0c00000010e33f25d678189078a24843c98242fe4c1217f26090bf930485fd00a02feaa9216f33c90a780000007bef0eeebdffb111f14490878a24843c4e2427e289210f26090bf92a485bd54242be289210f26090bf9224843d55242deaa9216f33c90a7999e4853c00000031f737666ef6d888f842fe18000000dcebffffa9803226f14490879842de8c1217f080000001904882640321890f840000002d7bedaff935fc093c912421e495011f25490b792a485bc512421e289210f56090bf9aa485bcccccd12421e00000024b3dda9e84e8c447c512421e4c1217f1449087aa24843d14242be10000000a54d2a69514ab121f2449087840000003fdbe7fbfc7f7c093d54242be6a9216f35490b789e4853cccc0000004db73f77b0e75888f8a24843d55242de10af930485fc210f55090af92a485bc20000001fedd7fdfa3fbe049e1000000019800cc000603023f55490b79998000000ebac7faed9fcb111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,11),(2,38)] 0 17 21 0x1a84857c512421e6a1215f1449087842be100000006e8b74dba4dd3121f26090bf9a84857cd4242be1087820000003fdbdffa7f3fbc09bc95242de689210f25a909f89c405fc98242fe100000001fe8ffc3fc3ff021f3449087840000003873c3be1d70ec487ccf2429e6889210f000000187005711fbf36223e8289210f1449087930485fcd5242de4c1217f34490879a24843c2501a023f3449087930485fcd4242be689210f414a62211f080000002850a142800a189179a24843cc02229e608a78000000ba4f774194bf3111f54690000000bb25fffc74603026f55490b7930485fc98242fe08000000ddef3dfeb9fe7026f25490b784b054047e489210f040000007fb7cff778fef81279aa485bc512421e6a9216f55090af99a54453cd2a229e60000003ed2dd5a970dec447c49a629eaa1215f326090bf9aa485bc210f080000007757beebb6dd7812789c405fc95242de4c1217f334490879998000000e3e47ded7db8b111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,11),(2,38)] 0 21 26 0x86a9216f14490879864453c215f26090bf9a24843c10000001decefadddb7be049e46b034229e611010f3449087992c0d08a79b0485fcc00000029d49e977effd888f9ab4453c216f55490b79a54847cd12421e689210f3449087820000003fcbdfe9fb7f3c093c20000001bddbde6deb76e047e695211f35490b79a54847cd2a423e6a1215f344908799a54847ccd5a229e6660000003e93df8898518c447cd5242de289210f35490b79aa485bd54242be6a9216f34490879ac4043cd12421e2a1215f35490b7999e4853ccc0000006da73fe3d8db5888f8a24843cd5242de289210f26090bf930485fccd12421e689210f56090bf999800000073e57dedfc9fb111f14490878400000026db3ef9f74c0c487d14242be689210f34490878200000037fb5efd6b5fec093c98a429e6a9216f3449087820000002f5abd78f56bdc08bcd5242deaa9216f25090afaaa485bcd12421e6a9216f35490b7998000000d9cb67c15575b111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,11),(2,38)] 0 26 31 0x414490879874c0000007df7f2fffee0189079b14453c215f36290a79a24843c98242fe411010f115c3e10000001d9dfdfd7b3ffe04de411013f30853ccc00000038d396f3feecd888fab04453cc9a629e625315f14490879aa485bc20000001bc9de7ef3b796243e66a9216f24a808f84a034047e61000000054a952a548953022f34490879aa485bcd8242fe6a9216f3138909f989c484fc0000000da7bb479c571888f8400000036bbfed7ff580c493cd6a427e08000000ffaf7bdffd7ef026f35090af820000003fdbe6fbfc7f7c093c962021e6a9216f35490b79aa485bcd8242fe679214f33c90a78427e60000003ef3dcf8d91fcc447cd5242de6a1215f35490b79a24843c98a429e689210f35490b79b0485fcc42229e679214f0000001b7cedbdbf9bf6223e289210f15090af9b0485fcd12421e4c1217f08801809fcd12421e6b5114f33344908798000000d9ef5eef7dc5b111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,11),(2,38)] 0 31 35 0x81000000028c2966949303123f0843c30000001f4dddfefebfc644de1087930485fc210f0843c210f0843c98242fe4c1217f0843c20000001ceddf9dfbb3be049e1087aa84857c210f333000000174dc2ec6998f6223e10000000ebcf5effddb03126f1449087930485fd54242be10000000fcef7f9ffdf3f024f12c80bf8a24843cd62021eac1217f36090bf89e4853cd5242de66279214f0000001f5deeb0fb86d6223e635114f0800000079d7cefe76f01890f8421e10000000f3ef1d4fe5ff3126f26090bf92a485bcd4242be660000003cfb8fe3ff7f6c447c4e2427e610af9a24843c98242fe6a9216f0843c30000001f59e8befeb7fe44de6a9216f26090bf840000003fdbf6dff67fbc087c22006027f080000000b162c58b062d81179b0485fcd5242de6a9216f144908798000000f3821b6abdebb111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,11),(2,38)] 0 35 40 0x10bf840000003593ec9f64600c487c512421e610b7840000003ff3dff6ff7fac09bc4a202fe489210f24a808f92a485bc95242de289210f55490b78a24843d58242fe6a9216f33330000001259eed4f42746223e625315f130908f842be4c1217f0843cd4242be4a9216f130908f8984847c4c2423e6660000003ae91febb77f2c447d08caa629e18000000f9ebffbf7df03125f12a98a7860000003f6afdfbf76fcc48fc488a22be235110f045fcc8a22be2611010f040000007bb5ff77feeef812f925404bc88a22be445115f125480b7987445bc502021e245115f211a888788d4443c46a221e21d116f00000009350497d22a0e02fe64d314f0c0000007cf45ffdf8b8189079a84857c215f26090bf9aa485bc512421e6a1215f20880879224843cd12421e6a9216f311e90000000016deefd1cfbf126f138909f8000000eb246def9ddbb111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,11),(2,38)] 0 40 45 0x20a24843c98242feaa9216f21c80a78a24843c512421e82a4ec02fe289210f14490878a24843c512421e1a531110f86b4e4447e289210f45090af8000000ba4f774394b03111f0c0000005c92fffeba3018137aaa485bc512421e4c1217f0c0000006ef7bfbddefc181378a24843d54242be489210f0c0000005cb172e5ca9418117aaa485bc512421eaa9216f15090af989e4853c4f2429e0000003e52dd5ad70c0c447c49a629eaa1215f3085bc216f085bc20000001dd5efbafdb706049e271017f085bc512421e6271213f0000001c5c8fbdbfb706223e180000002a6cda5cf9b03120f0857c210f0c00000009170b7e123e1893792a485bc94242be18000000f76ffeefedfe3026f15090afab0485fd55242de271213f13c90a78000000fb2e1feabde63111f0857c512421e10af8a24843c98242fe6a9216f0857c512421e10af842be10afaaa485bc215f13c90a79800000063ae6eccdded3111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,11),(2,38)] 0 45 77 0x10b7a904043c010f23c90a78954c4fd58242fea3d310f26090bfa954c4fc0000000240400c04001900000007a4f7e6260003121f52a989fa8f4c43c217f21c80a79134c53c217f085fc0000000040801006001900000009b4e7fc7b1003121f1449087a094c57c512421e451013f2188087989a405fcc314f56090bf800000053e57dedfc803111f55490b78934c53c512421ea25315f220809f892b4053c952029e44d314f004fc84a62beac1217f51298af98000000cbe57785d5403111f138909f8a24843c512421e10af89c484fc512421e271213f14490878021e441013f21a80a79314053c213f13880bf930485fc4e2427e289210f0c00000073e7dfbf7ef0191178000000c3802b8cfde03111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,11),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,11),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed11 : checkOwnerSeed 39 11 = true :=
  Free.cover_seed r39 (by decide) top11

set_option maxHeartbeats 0 in
abbrev top13 : Free.Cover 39 (Cert.seedSt 39 13) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,13),(2,38)] 0 0 12 0x522421e82bcf4427e10af840000001feb3fbebd567c09bc96242de481214f24090a78400000036f9ffeffd37ec09fcc00000067767adffaff7888f8a44843c502429e291210f215e7a213f55490af980000004fecffbff6fef111f3080000000bd65ef2f397b810f840000000468d1a3448d1c08bc96242de291210f25890b79204853d56242de481214f55890b7998a44843d0d2423e0000000bfb76a7e55e2c447c49a629e269211f325890b792a4857c902429e18000000006fe7fff3bef223f300000001f9bfe6fef7ce223e279213f0800000007f07bfc39ee1811f9204853c4b202fe481214f13c909faac485bd0f2427e6681214f00000001edbbf7be3b8e223e279213f0857c902429e291210f25890b792a4857c92a029e879213f000000009d37f7defdde223e481214f344890879800000003edffbff7e6f111f24090a799204853d122421e491210f43c909f9a1a4847c00000000f6ffdee3bd5888f99054053c902429e481214f3000000001dbff3deff9e223e881214f24090a79204853c0000000036ffdffbbf7888fa1e484fc902429e891210f0000000005bff7feffce223e6891210f44090a78000000000dffbff7feb111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,13),(2,38)] 0 12 17 0x8a55313f13c909f8a44843c99242fe6b1216f25490af8a44843c96242de4c9217f35890b79ac485bcd6242de681214f334090a7980000018fe9bb3337b67111f441298af8a44843c99242fe4c9217f3248908799ac485bcd6242de6666600000073f17dedf49f8c447d4aa627e291210f11e9887a934c53d56242de18000003df6beffde7fe3223f548908799244843c522421e44a844027e6100000037fc7eff8e5ff3024f25490af8a44843d56242de66a9215f334090a780000006d2dfa3ce2b8f111f52698a78a04853c99242fe4c9217f55898000000b9cd7ff973bef226f24090a79204853c902429e251016f26490bf8a44843c902429e6ab1216f35890b798000001ed2dd5ad70def111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,13),(2,38)] 0 17 22 0x627e291210f51298af9aa4857c215f26490bf9a44843c99242fe4cd214f26490bf82000000ff79ffedbdfdfc093cd5242be6681214f33300000038d996f2feecd6223e8a4d314f0857c99242fe10879aa4857c922421e10000003ed6ffdabf7b5f024f55890b79998000003aee1febb77f2f111f414890878a44843d59242fe6b1216f26490bf932485fc95242be491210f09508808fc922421e4c9217f14890879ac485bc20000001b3cd9e68e367e043e100000024c893264c1933022f35890b7aaa4857ccc02229e601114f0000005d25bba18a5f8e223e291210f0d39a8887cd6242de10b78a44843c95242be4c9217f25490af8a44843cccd22421e66679213f0000006c6dbfe7daaec6223e18000003e34f9afc57c03221f1489087932485fcd22421e291210f45490af89e405bc96242de259017f2489087ab2485fc522421eab1216f3344090a78000003ebadd61f70daf111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,13),(2,38)] 0 22 27 0x1147a621e6b5114f51298af842be69d211f0847cd6242de108786000000dfdb77bfbdef7c483cd6242de691210f26490bf9ac485bc20000007fbcffd7defefe049e691210f08000001ab56ad58b16ad89179874453cd122421e000000c3902b8cfdf9bc447d0c4a62be6b1216f34890879334853cd22421e691210f26490bf9a04853cd5242be681214f0000006df9b6e6fe6fde223e10bf9894c57cd22421e815114f35890b78a44843c99242fe691210f34890879a44843c99242fe6c9217f348908784000000ffd9fbebddbbfc49bcd22421eaa9215f34890879999a04853c00000174d62ec6998f3888f9aa4453cd52229e10af8421e080000037fad6fd7a5fef024f35890b782ac2c049e6b1216f55490af9a04853ccd02429e6000000ebba5fe6ed7abc447d56242de291210f35890b79ac485bd15242be6b1216f44080bf802fe00bf9ac485bd15242beab1216f334890879980000036d69ff0ec6daf111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,13),(2,38)] 0 27 32 0x21934c53d55242be10af9ac485bcd6242de291210f25490af932485fc922421e291210f35890b7984000000017bf379f4fbec49bd0f2427e6000000eb3265ef9ddb9c447c522421e6a9215f335e909f9ac485bc210f08000001efd4f5fb9bbf78127932485fc96242de6c9217f3084fccccc000001c7e0f3dbfb713888f9ac485bc216f35890b79ac485bc522421e491210f248908784000000dffbfda7bdfffc09bc10000007fd9fefb7eff6e049e6b1216f35890b79a44843cd9242fe691210f348908799a04853cc4f2427e666869211f0000007d2dbe3130a316223e625114f30857cd22421e6b1216f0843c10000006ff5ad7ef4bfde049e6b1216f26490bf82b844049e0ab0b012784000000f6dbb6f9b5edbc487d59242feab1216f31288a79aa4857cc000001e72474d57bd77888f9ae4453d0522421e691210f55490af84000000eeeb777bb9dddc487cd22421e659017f45490af9ac485bcd22421e6b1216f34090a7999980000026de9f9bd873ab111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,13),(2,38)] 0 32 36 0x291210f32088a78421e1000000023201908c0467121f2489087932485fd55242be66000000f3fa3f8ffdfdbc447c217f451e88a79842de6c9217f04000001fff66feffbfdd813784000000346891a3448d1c08bc922421e291210f35890b792c485bcd9242fe6b1216f14890879b2485fd56242de6666291210f434908f80000024b6cda9e84e8b111f451e9887a8e4453cd22421e1af3d111f89a4847c522421e6a9215f215e7a213f25e909f932485fcd6242de6b1216f35890b79aa4857cd9242fe66881214f1489087980000032cc16f3d4756b111f36690a79ac485bc30000007bf597bff6ef3e04de4cd214f12e80b79b34853cd9a429e6cd214f35890b79b34853c214f0853d0f2427e610a798000003ef6d9f8d91fc3111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,13),(2,38)] 0 36 41 0x8625315f1489087932485fc99242fe6419010f314890879ac485bcccc000000e7c2fbdbf93f1888fa954c4fcca2229e651114f52698a789a4847c30000007be97dffbeffc6447ea91210f324890878423e469211f308000001bfe3f7fc7aff981279aa4857c4d2423e269211f134908f9a1e484fcd102429e0000001b437e8f38ae2c447cc9a629eab1216f26490bf932485fcd6260000002e715ffe5cefbc89bc96242de42bcf4427e491210f12c80bf932485fc522421eab1216f55490af9aac485bcd6242de6000000fb49756b5c37bc447d0d6242de108788af3d109f842be10879164c000001fff4ca77fbf99893784000000f9e89fedf1d9bc49bc96242de10878421e10000003dbe3ffbff6dfb027f36490bf9980000014ee0f4bbf7feb111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,13),(2,38)] 0 41 47 0x2954c4fc522421ea25315f0857c99242fe449013f26490bf9094043c484a62be4a1013f300000038d996f3fee806223e8a4d314f0857c99242fe1087912404fc922421e10000003e56ffdaff7a03024f0d79e888fc522421e000000e9b87faeddf80c447d0522421eac9217f085bc99242fe4c9217f24890879b24043c25422023f25e8087842de291210f085bc34e6a221f0d79e888fc216f15490af8000002e92ddd0e52f03111f43134908f84000000df7b7bffed7e0c093c97a027eac5010f25890b79054053d59242feab1216f30000006db9bdc7eeeb06223e18000003e24f9afcd7c03221f1489087842be10af842be10afab14043c50202fe10af9244843d59242fe10af842be10af998000003eaadd61f70d83111f452a989f89e484fc522421e4c9217f35890b792a4857c522421e4b1216f26490bf9ac485bcd6242de6b1216f24090a7980000018f69bb3377b63111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,13),(2,38)] 0 47 77 0x451e98878aa4857c215f52c809fa8f4c43c210f522809fab14043c962029ea55313f00000002104a09000006400000043902b8cfc000c487d14a2029e210bf8000000100240480000320000004df9b6f6fe0006243e10bfa8f4c43d47a621eab1216f52a989f90e4053c89a629e8a55313f51e988786bcf4447e23d310f52a989f8000000100200420000320000004d358bb1a64006243ea55313f51e9887a954c4fc882029e4c9217f26690a7aac485bc95a029e0000000000400100000c8000000d7d61dddfb801890faac485bc522421e279213f26490bf89e484fc4f2427e425315f52c80b79134c53c522421e2a9215f13c909f980000034d69ff1ec6803111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,13),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,13),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed13 : checkOwnerSeed 39 13 = true :=
  Free.cover_seed r39 (by decide) top13

set_option maxHeartbeats 0 in
abbrev top14 : Free.Cover 39 (Cert.seedSt 39 14) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,14),(2,38)] 0 0 10 0x12698a78a14853d55a42be10a78427e485214f24290a792d485bc017f45690af9ad485bd0fa427e87d213f00000001fd68cfbdeb3e223e285214f0843c49a400000007fafc9f7be5fc09bc952027e4b5216f244808f89f484fc90a429e66685214f00000001fc7fecf4f59e223e285214f13e909f89f484fd55a42be269017f25690af9214853d15a42be87d213f3000000003d7fe7fcf3b6223e285214f44a90879214853c8fa427e47d213f45690afa254843ccc00000003b5ff1ff5e4f888fa1f484fc210f320c80a7a2b4857c20000000005f77edd9e3e04fe00000000f0ffdffbf97c447c4440000000037ffeef7fd198a784000000005a5ef2f396bc087c017f43e909fa254843d12a421e6000000005affdbf8fe7c447c20000000009efffacd79604de87d213f43e909f908404fc90a429e0000000032fbdffbbf7c447d0fa427e6485214f44a9087a254843c0000000035ffbfb7fa7888f89f484fcc90a429e86d211f44a90878000000002bff7f6ff57111f13e909f89f484fc90a429e285214f44290a78000000000bef7feefdb111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,14),(2,38)] 0 10 15 0xacd217f52642a10000004bfdafefcc500604fe285214f14290a7933485fc55a42bea2cccc40000007ff9addd79ffec09fd4440000004040800480851900000037e6affb6e4f5f026f24290a7930484fc90a429e44a844027e4cd217f26690bf92b4857c2000000586cec37741bbe047e485214f55a90b7aad485bcd6a42de6666000000d2c873d0a14b7c447c52a421e2b5216f085bd55a42be10000001feebfcffe9d7f026f25a90b792d485bc4d202fe485214f24290a799800000196e8ff5eebf9f111f51298af8a54843d15a42be8ad215f080000002814140a02051811f8ab4857c96a42de411013f24290a7aad485bcc2000000001c7ce3e51f3e243e600000034fabfcdf3765c447c49a629eab5216f0c00000033e5fffee75ff9137a2b4857c9181f884fc20000000e3d71fb8ddc7e043e2ad215f4088087a034043c862023e895210f24290a7aad485bd56a42deab5216f313e909f80000005fa98c6ba8f5f111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,14),(2,38)] 0 15 18 0x56690bfa8f4c43d0c9a629e2ad215f55690af933485fc114f5690afa8b03f109f933485fc4d202feaad215f35a90b784000001a771b4ee929ddc093d12a421e691114f33080000000077b7bdb5ecf890f99800000191eaf7374dc93111f452a989f8a54843d49a629e10b7ab3485fc99a42fe8ad215f26690bf86000001b9727fbf62eefc89bc2000000ffbdb9dff57f7604de1000000183060c182060f022f26690bf933485fc99a42fe08000005fbefff5ba7fff026f08000003ef77fdefd7bdf8127ab3485fcd5a42be666000000643216d5abde7c447d59a42fea25315f13c98878a54843d56a42deaad215f08000003aff17eef47f2f8137860000017f5adffef2bdbc09bd15a42be4c1213f14a908791331910000004fde7ef3f49fbf021f55a90b7933485fd55a42be1b03f111faad485bd56a42de695210f55a90b7999980000074b21cf42852df111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,14),(2,38)] 0 18 21 0x180000077eedfbf3ee003222f31298afaad485bc210f13888000006ffebfb99eff7f026f26690bf91aa11009f92d485bcd6a42de6b5216f55690af9ad485bc3000000fafdeff775ffde44deab5216f3333334290a7980000074fe3bf0323a47111f15690afa2954c4fd56a42de18a78829e25315f14a9087933485fd55a42be4d1214f26690bf930484fc96a42de10000005bf6eb7edc6fdf024f13080bf92d485bcd2a421eacd017f35a90b7ab3485fcccfa427e885214f33e909f80000000fcb006cebd9f111f31298af933485fcd6a42de08000005d7ab7feaaf76f026f25690af8400000154f8aa7e113f2c08fc2000000ef0d787bc1de1e043eaad215f24a90879254843c25422023f46290afab4857cd6a42de6b5216f34a9087ab3485fcd6a42de6b5216f343e909f8000007df298c6a21f5f111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,14),(2,38)] 0 21 24 0x28f4c43d03000000e885643b21d006443e1a837110f9a54843c3000000efd5bf7afdfbe6445e695210f0843cc2a6000001ed787537daf8ec89bcd6a42de4b5216f34a90879254843c10000009ffcffe3fd3ffe043eab5216f14a90879a54843cd6a42de685214f35a90b7999f484fccfa427e61000000000edffcdeff9f126f000000c9d071c97034be223ea3d310f56690bfa8f4c0000034ba5ee9743c0189079ab4857d15a42beaad215f0800000105202941420a1890f933485fc99a42fe18000005f2abafebe57f7226f26690bf933485fc99a42feaad215f13480bf9ab4857cd2a421e8ad215f34290a799800000386087e27ebd9f111f415690afaab4857d47a621e18000002d7ea3ff5af803126f31298af8ab4857d55a42beab5216f26690bf933485fc99a42fe10000007ffebffa7eff7f026f26690bf933485fc3000000f5e9d7ae5cbd7e045e4ad215f55a90b79a54843ccfa427e695210f33e909f9800000080897f35e79db111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,14),(2,38)] 0 24 28 0xab9114f35643e310f45690af933485fd15a42be295210f04000001bff5fe7377fbf81379a54843cd6a42de6b5216f26690bf89a405fc99a42fe10000003fbeffd77e7fff026f08000003bf55f6ebb6fd7812799f484fcccd0a429e6895210f000000bb190ba6ede83e223ea3d310f35a88a7aab4857cd6a42deaad215f34a9087820000009ffad3bfda7ffc093cd6a42de6b5216f35a90b7933485fc1000000ef7dfdcffdbdfe049e689017f096878493c25a1e124f35a90b7999a14853cd12a421e0000017632178ddbd07c447d0d62229e2a7c7c621e6b1114f35a90b7933485fc2000000b568d5ab54ad56245e6ad215f040000022c50b122c58b18117933485fcd2a421e4cd217f08000002f777b3bdd5eef890f9a54843cd2a421e6b5216f3334290a79ad485bcccd0a429e6600000193c0a3ded2294c447cd5a22beaa5114f30e88a798f4c43d00a62fe435010f23a88bf984405bcccc0000037ff3fbdff6fff88979a0405fc48aa22fe411014f10800000037f6ffdff37f7890f889a94453c2000000007cf7f7bdbcfe245e615115f30a88af8000003ef0a70b7ce14f017f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,14),(2,38)] 0 28 31 0x63d310f40c000003eef7f5fff5c0189379894c57cd2a421e6ad215f34a90878421e6152000000fffd4de7fdfe9e04de6b5216f35a90b79254843c16632021f35a90b79ad485bcd2a421eacd217f35a90b79ad485bcd6a42de66b5216f45690af984000000003bd8f3faff3c49bc0000032741c725c0d2f888f842fe6c1114f0c000003ec77e3ff17c01890f9a54843cd9a42fe10000007ffebd7bfeff7b026f25a90b79ad485bcd6a42de6b5216f36680bf84000001ffeafdf77bfbbc08fd15a42be695210f35690af84000001ebfbf5ffd3ffec09bc1000000b9cddefb719fbe04deab5216f34a9087a254843cc30000000019eedfcd779e24de600000156ba1d5191dc3c447c52a421e8625114f31298af933485fc99a42fe66bc4c229e6ad215f04000003f3d5fc7bb7cf78127933485fcd2a421e4cd217f0800000264c1912644993811784a844047e695210f35a90b79ad485bcccd0a429e625114f3334290a79980000064f028b7b48a53111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,14),(2,38)] 0 31 34 0x36888a79b44453cc9a629e108782000001f9eadf3ddbe7bc093c99a42fe1aa11011f9b44853cda2429e6b5216f36890a79ad485bc20000008f3c479e21cf16247e10a7999998429e6000001d3f8cfc1c8e91c447cd9a229e8655313f32698a784000001f55beaff53e00c487cd6a42de6ad215f35690af9ad485bcd9a42fe6b5216f35a90b782000001f7f0e7ffebe9ec09bc99a42fe4cd217f13480bf9ab4857cd6a42de685214f35690afa254843d0fa427e600000020224fcf79e76c447cd92229e8625315f360909f8ab4857cd5a42be82a0dc423e6c1213f360909f9988000001000000220008320000009ffd79fb3dfefe04de4cd217f26690bf933485fcd5a42be10000007dfafdf6faf7ff026f360909f9b3485fcd82427e109f99800000386085e37ebd9f111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,14),(2,38)] 0 34 37 0x147a621e8a55313f51298af8ab4857cd5a42be4cd217f080000002814140a02051811f933485fcd5a42be4ad215f35a90b78400000137f8a6ff10dfec093d12a421e6b5216f330c0000000055fefff7feb910f99800000191eaf737cdc93111f32698a79ad485bd56a42de4452000000ff7c3fef8dfdf6049e42c0fc427e1000000771e98fdc6ee3f021f15690af9254843cd6a42dea8c014021e10000002b568d5ab46ad7022f35a90b79b3485fcd9a42fe695210f36690bf9ad485bd56a42de627d213f000000fbe5318d443ebe223e8a55313f432698a790f4453cd2a421e1000000050082814040a3123f35690af86000001fdf8b7fffbf9ec89bc9a2429e180000077eecdbf7efdfb222f35690af9ab4857c99a42fe6cd017f35a90b79ad485bcd6a42de6661000000001c29e14e0a3b121f34290a79980000060dc2467cce993111f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,14),(2,38)] 0 37 40 0x452888a7a060000000ff3fc3febc00c483c56a600000175d3adfeeba00c09bc52a421e18000007750be9df4ee03221f13498000007fb4f78afeeb03126f0c000003ba67f2ff74fc1813786000001f9a3cd7e6bf30c887cd6a42de180000077fcbeffeeff7b026f14a908788a32110000007fbccff7d8fefb024f35a90000007f7cf6fffeffeb026f25690af8a54843c99a42fe6cd017f13080bfaad485bcd9a02fe68bc0c021e295210f14a9087a2b4857d55a42be4ad215f313e909f9ad485bd0fa427e48a064600000000235fffe25f6c09fcc00000080600090d72c5888fa1924453c210f0c000003eff17ffff2c018907842de6cd217f26690bfaab4857c210f13490000007fee3fcffedd7f026f08000003e7e0f7efc7d9f813784000001ffb8b7dffb7d6c09bc99a42fe4cd217f26690bf89a405fc2000000fed4dfdaf9fb5e049e6cd217f55690af999800000190c05b56ef79f111f = true := by decide +kernel
  have h11 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,14),(2,38)] 0 40 43 0xd0a429ea3d310f432698a78ab4857d55a42be4cd217f124000000ffdd7ffbbdff06629e10000007fe86fff2cffc3024f220808f908404fd55a42be6b5216f0d41b8887c50a429e6b5216f33000000321d5ee6f9b906223e8a55313f14a9087a934c53c216f56690bf933485fd15a42be4cd217f0c00000372a4ff7ee5dd19137860000017ccb7ffef9df8c89bc4541b8847c99a42fe4cd217f26690bf86000001ebd3af5eb97a8c08bc2000000fbcdff7bfdef46049eacd217f55690af999800000190485b56ef783111f136908fa894c57c4da423e295210f136908f86000001f8c9fc6efa374c08fc3000000ba5565f774afc644de26d211f260909f91b4847c3000000fdf5fde7f9ffe604de6b5216f136908f89b4847c3607e223f136908f9ad485bd56a42de295210f14a9087999980000074b21cf42852d3111f = true := by decide +kernel
  have h12 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,14),(2,38)] 0 43 46 0x1800000776edfbf7ee003222f51298af842de1087a8b22718000006f7ebfb9defe03026f26690bf86a844047e10b7842de10b78ab4857c216f0c000003ebf7bfdfd7f019137842de66000001d1f8efc1c8e80c447d56a42de8225315f56690bf8a54843d56a42de18000007f1cdfeffebf03226f0843c3000000db356eddb97606045e8ad215f26880a7930404fd03a021e261017f25a90b7aad485bd59a02feab5216f25690afaa54843d15a42be0000007250521e3bdc0c447d49a629e10af842be18000006e5c9fefdcbb83226f0857c3000000fe9df5fffdbf0644de4c1013f0857c92a421e425013f09508808fc215f35a90b78a54843cd6a42de180000077cedfbf7afd83222f0857cd6a42de10af98000007dd298c6a21f03111f = true := by decide +kernel
  have h13 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,14),(2,38)] 0 46 51 0xa55313f51e98878954c4fd4aa627e455014f51e98878ab0405fc89a629e23d310f14a90879800000000284000a00032000000c9e051ef690006243e10bf8600000152a14a952a000c08bc216f52a989fa8d4043c99a42fe295210f413c80b7aa9404fd47a621e1887800000004008008020032000000aa6d4ea6e98006243e295210f40c000002ce875dd1e38018127a954c4fc95a42be295210f0843d49a027ea3d310f004fc96a029eaa9013f22a989fa8f4c43d4aa627eacd217f13e909faad485bcc0000000800080004001900000060e838e4b81003121f51e9887ab3485fd56a42dea25315f41298af9134c53c89a629e295210f22280a7933485fc99a42fe4cd217f55690af92c4053d55a42be295210f55690af800000386087e37eb803111f415690af98f4c43d47a621e180000074e6e3ffeac803026f55690afa094c57d44a62be44d314f26690bf8a54843c88a029ea31010f26690bfa8f4c00000016b3283d66401810792b4053c84a62be295210f13e909f800000080897f3de7803111f = true := by decide +kernel
  have h14 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,14),(2,38)] 0 51 77 0x55690af92b4857c55a42bea59013f1224809f9214853c992029e4b1014f22698a7a8f4c43c000000030040040000190000001d8c85f3760003121f51e98878ab4857d47a621e22223d310f085fc000000031040044000190000005d8c85f3768003121f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,14),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)) (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.app (Cheap.HC.of h9) (Cheap.HC.of h10))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h11) (Cheap.HC.of h12)) (Cheap.HC.app (Cheap.HC.of h13) (Cheap.HC.of h14))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,14),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed14 : checkOwnerSeed 39 14 = true :=
  Free.cover_seed r39 (by decide) top14

set_option maxHeartbeats 0 in
abbrev top15 : Free.Cover 39 (Cert.seedSt 39 15) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,15),(2,38)] 0 0 14 0xa24853c210f0843c512429eab9216f30853c210f0843d16242be1000000001ef75f6d7daf126f300000063b4dfdf7af76e223e8ab9216f262909f8421e108799ae485bcc000000dff3cd7fed7df888f8421e1087aae485bc210f138908f8421e10878421e10878421e489214f0843c30000000fedf7f7fb3bfe447e881213f300000014ccbfd7713d7e223e18878a24853c215f0843c210f0c0000003fb3dfdfef6ff911f8421e489214f1068087aae485bd16242be6600000006e1d7bff796bc447c4e2423e6489214f24490a78421e4b9216f0843c3000000003dd7ffebef76447e0000000fd9fe3f73defc447c300000000ecfffef9d7fe44de108788911d00bf92a404fc902427e285110f5890af9980000001fe7ee6fdebbb111f0843cc912429e600000003f9ffbef7f6fc447c210f30843cd16242be6600000001b97fbf77fa7c447d102427e889214f30843c00000001f2ff7feff9f888f99a535088f98421e889214f000000001cffdffbff3e223e881213f324490a78421e0000000009ffbff7febc447ccc210f0843d102427e108780000000027feff1fdb7111f320e80a7980000000007feffdffbb111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,15),(2,38)] 0 14 20 0x954c4fd57242deab9216f0843c3000001ffecff7fbbffde443e4d1217f08000005ffe7ff7eebffd810faae485bcd7242de689214f334490a78421e660000036f71ff2f7362bc447c210f1409887aae485bc35272221f0843c210f0c00000637f1dd7c6ffbb893792e485bc9aa429e108792e485bc210f08000006fff7fd3d6ffff8137ab1405bd5a242fe1087999800000e93a29666ddfbb111f40843c210f52a989f9894c57c210f35890af8421e10878421e6b1215f0843cc210f33300000183f4f71eeabd76223e81887842de108786a4e4443e1087934485fc210f0843c210f25c90b784000003bb79dbeec776fc087c210f15a98000003e76ffff78efff226f14490a79999800000f2ce3763e8bf2b111f0c43d0512429e289214f55890afaac4857c4ca02de1087ab4485fd57242de10878421e10878000005bde7f8dccbbbf111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,15),(2,38)] 0 20 25 0x22134485fc2000001ffacdef7fb59be04de4d1217f080000077ee7efdcedfb9812782000002fff3ffaff5ffec087c9a242fe689214f35c90b7a2c4857cccc000006df72ef1fe4fc7888fa20421e86b9216f080000028402142840a01891786000003bf6afdf3f7efcc88bc2000001fcd4fe6afb357e247e4d1217f0843c210f0843c97242de10879a24853c210f0000018734f15b7bdf7e223e18878421e64b1215f0843cccccc000007cff3f777eefc3888f8421e18878627e84d1217f35c90b786000002cfd07eb1f59fac887c9a242fe4d1217f0843c210f08000007fff7ed7befefd8137840000029470a3a51528ec487cd7242de080000077befffe6d7fff026f0843cd12429e66660000024f387ca9a3b8fc447c35272221f0843c210f26890bf934485fcc210f0843cd17242de108798421e1087999800000ebe45defb836b7111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,15),(2,38)] 0 25 31 0x1087842feab9216f40843c210f0843c210f26890bf8421e10879ac4857cd102427e66000000c7e8bb9ef7fccc447c310f35890af8421e1087998405bc9a242fe10879ac4857ccd102427e66000003edf97d9b76fa3c447cd7a229e86a5211f0843c210f26890bf9354853c210f25890af8421e10879ae485bcd12429e66000001ede894bf77fe5c447c210f4080000039fd4fee7e73f9890f84b844249e4c5213f0843cd6242be108782000003fdf37f3ee7f7dc093c210f0843ccc210f3000001e7f4f21fab5f76223e10879ad4453c210f35c90b79ae485bc210f35890af9ae485bcd7242de1000000bb7cdbeecd76fb121f0843c25a1e124f3335a88a7998421e000002ed79fb2b86e0fc447cd62229e6b1114f0843cd62229e10878421e6b9216f0843cd7242de8b1215f34490a799800000ba3e7ee7bdf7a7111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,15),(2,38)] 0 31 36 0x621e1887934485fc210f0843c2000001ff7dbbfffafbf604de1000000bffcdfeffd7ffb021f35890af8421e666666000003afb957b7b5d63c447d0caa627e6d5114f36a90a78421e10878421e6d5214f36a90a78421eab1215f36a90a78421e61000000001e6bebb8fe97126f000000f6ec1f1fb1fd7e223e10878421ea55313f51298af9b4485fc9a242fe1800000ba7667f774efdf226f0843c20000017eb9e5dfaafd76043e12a11011f9ae485bc210f55890af9999800000e1ba76e6f5edab111f0843cd6242be64d314f0843c210f0843c9a242fe12b13011f9ac4857c210f33333000001b3f4e3df7baf0e223e818878421e10879b4485fc210f30843c210f0843c210f0843d16242be6b9216f0c000007ffb7edffcfff7910f8421e10879a204c00000003b7cfdfefe7f911f9998000003a6e5ce788ba97111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,15),(2,38)] 0 36 42 0x40c43c216f0843c4e2423e1087934485fc210f0843c210f25c90b784000003bb59dbeed7768c087c210f0c0000019ab05335e0a6191078a24853ccc0000079631bb1f65f91888fa954c4fd04fa621e665310f0c000007af93dfddefc01911fa094c57c9a242fea4d3000001ff747fef8bfde6049e4b1215f0843c2000000f5e1d7af5abd66045e4b1215f13280bfa2c4857c89589804fcd7242deab1215f0843cd6242be10878421e10878421e6b9216f14490a7a2a22718a780000028f8306c356333111f0843c310f435c90b790b54510a79ac4857d56242be265016f0843cda242fe6b9216f0843c210f0843c000002dee3fc6e6dddd888fa131484fc210f0843cc210f0843d57242de66000003eff9e6bf73be7c447c210f0843c210f35c90b78600000147babffa877d0c49bc4e2423e10878421e1087934485fc210f0843cd7242de1087860000005fdaefeff6f7fc88fc210f440909f98000007a661fe3b89ebf111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,15),(2,38)] 0 42 48 0x18879ab54043c210f3000001f3fcfddffbb006223e10878621e1087a134485fc216f21298af842de10b78421e1087a894c57c35272221f085bc210f0c00000387061c3860e0181178421e24d314f3000001259c3e54d1d806223e2b1215f26890bfaae485bc210f0843c83a029e1087aae485bc210f0843cc210f0843c000007db33bf4fe1a01888f842beab9216f0857c210f0d49c8887c215f56280879ae485bc512429e10af9842be1087800000db9c7fcbfcd803111f0843d4aa627ea25315f416282213f0843c210f0c00000264d0fef4cbb81913792e485bc9aa429e108789e405fc210f0c000007fab7ff77efec1812784a82c04fead1217f0843cc00000748d14b33eefc1888fa0421e1087a954c4fc4c2621e1087aac4857c210f0843c210f55890af8421e6108799800000c1ea7b8f7d5e83111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,15),(2,38)] 0 48 77 0xc43c44310f14490a78000000404c0900000032000000f6f44adfb80006243e1087842fe1887802fe10bf800000040480d0080003200000167f4f21faa0006243e1087a954c4fc310f55c90b7a94404fc210f45890af9aae485bd57242de1087a954c4fc000000000000008000190000009b5e7ecae18003121f0843d4aa627e1887aae485bd56242be44d314f14098878621e24b5014f0843c00000000000400000019000000ab1e4b6fddc003121f0c43c9a242fe18878621e255313f0000004801003002000640000034fb9779ff2000c487c310f0843c310f0843c210f0843c00000083042280008019000000c39a78afbde003121f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,15),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.of h8)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,15),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed15 : checkOwnerSeed 39 15 = true :=
  Free.cover_seed r39 (by decide) top15

set_option maxHeartbeats 0 in
abbrev top16 : Free.Cover 39 (Cert.seedSt 39 16) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,16),(2,38)] 0 0 15 0x47a621e4b5215f25e90b7aaf485bc93a421e48d214f25a90af9af485bd11a429e685114f3000000effcbb9bf5eece223eabd216f14e9087aa74843c97a42de10000003b3cd9eecb767b021f325a90af980000013fef9ddfb7f7f111f11e98878a74843c96a42be49d210f24690a79234853d13a421e8b5215f14e9087980000017beff92fabb7f111f344e90878a1484fd57a42de1087a274843c213f25a809f921484fc96a42beabd216f1389097a74843cc0000003f06bcfddcfbd888f8954c4fc91a429eabd216f25e90b79234853c91a429e885213f300000007d57fbff75ebe223e4bd216f4088087840000000fb3fbef6f4ffc09bd13a421e6885213f00000007fdfdbff7aece223e89d210f25c80a792a404fd13a421e600000007dbff5fef6dfc447d10a427e89d210f34e908799e405bc90a427e48d214f45a90af9980000000faefdbb9ed5f111f3442909fa274843c00000003f7fef7dff3f888f99b4447c010f3442909f800000001effdffbff2f111f3343a908f800000000effdffbff4f111f0800000000171bfbdfae18137a21484fcc91a429e6000000000bfe7fedfdbc447c91a429e48d214f30000000005ffbff77eee223e88d214f33616111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,16),(2,38)] 0 15 21 0x14aa627ea4d314f26a90bfab2484fc9aa42feab5215f25e90b79af485bcd7a42de68d214f334690a7800001f6fed71eabfa7f111f0c53c314f40d51d8887c215f14e9087935485fc53a421e1087935485fc9aa42fe12705013f92d4857cd7a42de69d210f3080000000017bf7eddfbb8917800001d124f6dd5bf777111f4335e90b78421e4c9213f313000003fefdf9ffd7f7fe02fea8c824021e6bd216f55e90b78ad4857d13a421e60000075fb3db672ffdec447c217f4085bd53a421e29d210f0c00000feff5f79f9ffff913792f485bc9aa42fe29d210f0960a808fd5aa42fe29d210f55e90b78a74843ccd1a429e666885213f000002e97d5d3d07743e223e18878aa32718a7935485fc9aa42fe48d214f24e90879234853c91a429e48d214f30800000001b79dfccfe37890f9980000077fabf4fa9ef1f111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,16),(2,38)] 0 21 26 0x22135485fc9aa42fe6b5215f24e90879274843c2000003fdf9ffaf77f7ee049e6b5215f35a90af9a34853cd1a429e6000006dffa9c5aeafdfc447d157a42de8625315f26a90bf9ad4857c9aa42fe4bd216f35a90af935485fc97a42de49d210f35a90af9a34853cd7a42de68d214f0800000001e3ff1fd8fbd890f9800000d6fa50d9fbd67b111f4454e908784000003845826e127080c487c53a421e4d5217f26a90bf935485fc4d202de1000001defabbdd737bef024f33344e9087800000f3d673dd7afb77111f085fc30000033f7cfdf9f60006445eab5215f54e90878a74843c97a42de649d210f14e9087ab5485fd57a42de6bd216f334690a79a74843cc000009b775fe751d6b7888fa28f4c43cd7a42de275211f26a90bfab64853cd3a421e1800001fdbeebf77b7fd7226f0800000ded16f68b5b45b811fab5485fcd7a42de6b5215f34690a7800001b7ce9fd359bf7f111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,16),(2,38)] 0 26 31 0x863d310f35a90af842de69d210f26a90bf9274843c1000002fd75e9bf55faee043e6bd216f35e90b799af485bcccc00000d8df774dfd578f888fa934c53c3000003ef65feeff6c00624de629114f0857cd3a421e10879ad4857cd6a42be6bd216f344e0a017f35a90af84000002850a142840a14c08bcd3a421e66885213f3000001e6e87abaf7b6d6223e6bd114f31e98879af4453c9aa42fe69d210f26a90bf99ad4857ccd13a421e60000074ff1ee7fcfbdac447d0216f35e90b7935485fcd3a421e10000017bbadddeeaf773121f26a90bf935485fc1000003faddff1bf7eb7e049e69d210f35e90b799a34853cd3a421e666000007d32bf43fa9b97c447d14aa627e8a25315f55a90af9af485bc992427e69d210f0400000ffcf5fe7fd9fbf8137aad4857cd7a42deab5215f34690a799980000076d6f6c7795f77111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,16),(2,38)] 0 31 35 0x8a3d310f435e90b79af485bcd7a42de4d5217f26a90bf935485fc200000177f5ddffe3bfbe04fea79016f326092300000012f559ffd797be44fe6b5215f44e90879a21484fcc0000073f1316ffdebb1888fa1b2484fcd92427e6c9213f0843cd7a42de44b054027e6b5215f36a90bf8427e66000007df81df57ef7dec447c217f14e90879934c53c216f34e9087aaf485bc36486223f26a90bf935485fcd6a42be6bd216f0800000fe7f7defedf3ff813f9274843cdaa42fe622000007ffdbeeefeffefc05fcd7a42de10000001e780b3c039e03023f34690a79af485bcd6a42be666000004d668ad0ce3bd5c447d03000002f9ddfbfdf0000644dea55313f432698a79934c53cd3a421e4d5217f34e908792d4857cd3a421e10000017eceedcef99fdb126f35e90b79b5485fcd3a421e8b5215f34e90879999800000707e3ccd59df63111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,16),(2,38)] 0 35 41 0x85fc30000004dc06e13708006443e4d5217f25e90b79274843c9aa42fe8b5215f55e90b798600000000e9fbf7efdd8c88bccc00000bbfd5fa7d5f789888fa934c53d14aa627e651114f0843c96a42be4bd216f0800000b6dc36edb56db9810f8421e1087aaf485bc210f36a90bfaaf485bcd11a429e180000000047efdfbf7eb222f3000000a7f8bb92f7e6c6223ea3d310f31e98879ad4857c9aa42fe4d5217f35a90af9274843c97a42de1000001fbde7f7bfbef7f024f56a90bf9ad4857cdaa42fe6b5215f334e9087999800001b7be2f90dada3f111f52a989f9914453c30000006bdc3def16c006247e4d5217f26a90bf935485fc97a42de6bd216f24e908782b054047eabd216f36a90bf9af485bcd7a42de6bd216f33330000016fe55637337e36223e6d9114f0c00000f8f767bf3df001890f9b64453cdb2229e6d9214f36c90a79af485bc1000003fdf9bfbf77f7ee049e6d9214f30853cd7a42de10a799800001b36a9fdbfaaf1f111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,16),(2,38)] 0 41 46 0x2954c4fc215f26a90bf842be10af842be4bd216f0857c215f0857c51a429e000007d9fb5c7aafe80c447d47a621ea55313f40d51d8887c215f26a90bf8a74843c210f26a90bf935485fcd92021e4b5215f35e90b7aa74843c00000e8927b6ebdfb81888f8a74843d157a42de108790a4043c88a023e4c9010f26a90bf9af485bd56a42be89d210f000003af99edb3b7fe06223e10bfa042dea9d210f14e908786000007f7bafbcfefff0c89bc4ea423e4d5217f13a908f91d4847c4ea423e275211f13a908f8a74843c4ea423e6275211f333000002e95d5d3d077406223e28d214f452a989f86000003ce1b70fb87800c487c215f26a90bf935485fc30000033281d66507acc6441e4b5215f26a90bfa0a4c00000dcfb7dffb9f7f1913784000007bbcbf77deeef8c093d43a02de1ac15011f8a74843d05242beb5215f0800000dfb97bf73d7ee181279af485bccd7a42de8b5215f330c00000001b3f7efdfbb19117800000c76058d9795163111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,16),(2,38)] 0 46 54 0x10bfa042fe10bf8a74843c217f415a90af80000153fc7bdff20003111f4085bd47a621e45d014f52e809f9324053c9aa42fe22c90c427e8ac5010f55e90b798000000100000000000320000036995fa1fd40006243e8a3d310f52a989fa2ad4857d47a621e0000000100000202000c800000e9df7eefb18001890fa28d4043c89a629e4c1014f22698a7a2954c4fc50a427ea4d314f0000008000100200000640000069ffa9c7aea000c487d157a42deabd216f51c80879134c53c489a629e8a55313f51e9887800000010021040000032000001adf4a1b3f78006243e28d214f12698a7aad4857d47a621e4d5217f26a90bf935485fc972029e22a000006effbfdfde7c00cc43cc0000079eb39efbd7801888f842fe18000019dbe7efdfb0003222f55a90af8a74843c53a421e10b79ab14043c216f14e9087a094c57c216f085bcc000009a775fe751d401888fa8f4c43c9a2021e49d210f55a90af8a74843c84a62bea9d210f142909f800001f6feff17d3f803111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,16),(2,38)] 0 54 77 0xa4d314f52a989f9134c53c010f11648087a934c53c00000004021010000019000000f3743ddd780003121f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,16),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,16),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed16 : checkOwnerSeed 39 16 = true :=
  Free.cover_seed r39 (by decide) top16

set_option maxHeartbeats 0 in
abbrev top17 : Free.Cover 39 (Cert.seedSt 39 17) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,17),(2,38)] 0 0 16 0x6ac1216f56090b7a2e4857cc922429e8c1216f24890a7aa84843c200000001000408002046045e66a1210f000001def9fe5f0be5fe223e8ab9215f0c000003fee7f7ffb7fdd910f899405fd58242deab9215f44890a7aa84843ccc0000037fa7fdff9395f888f9ab0485bd58242deac1216f26090b79ab0485bcc0000017fe735ffb9f7f888fa0a2484fc542421eac1216f5509087ab0485bc942421e4a1210f56090b7998000000d6cbdbef7beef111f14890a7860000003cfbbf7fdf380c88fd18242deac1216f144909f9244853c98242deab9215f45c90afa284843c0000007347ddf7bcf7f888fab0485bd542421eaa1210f13680bf930485bd01a021eaa1210f080000002bd7ef7f973fd8137a244853ccc0000003de6fc7d9775f888fa1e4847d122429e6491214f25c90afaa84843c200000000d03e81e40da6243e0000000f63faffcfdbfc447d112427e889213f45c90afa054043d142421e00000007b3f6ffdfebfc447cc922429e6aa1210f300000001f9bf7beff9fe223e610a79800000007cbfbff7feff111f334444023000000007ddf7fefb6f6447e600000000f3feffdfe9fc447d542421e879211f330000000039ef7feffd7e223e6801213f330000000019df7feffdbe223e10b7a84843c2000000000064c983264e045e491214f30000000009ef7feffdde223e66491214f0000000001ff7feffdee223e889213f24890a798000000000ffbff3fefb111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,17),(2,38)] 0 16 22 0x1509087ab74c4fd58242de625315f5509087ab0485bc210f08000019bfc6f7333fbdd89379374853c97242beac1216f25090878400000affd3febdd5ffac087c8960a804fd5b242feac1216f3333300000749d14b32eefdc6223e82a1210f085bd58242de18000017d8aee5f32fb03221f13c908faa84843c97242be26d017f26c90bf8a84843d58242deac1216f350908791f4c00000216b28a5c30b5d913faae4857cd22429e6000007a671fe3a89ebfc447c314f56090b7aae4857d58242de265017f26c90bfab0485bd58242de66691214f33000007dbf8ff36adf47e223ea3d310f4325c90af9284843ccccccc00001f3fe7ddff3bf0d888f8a84843d47a621e8a55313f14890a7936485fc9b242feac1200000197b94feb27769604deab9215f08000005ffa7fd7f8bff5810f8a44853c97242beab9215f35c90af99999980000186e8fb9bd3b6a3111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,17),(2,38)] 0 22 27 0x984c5bc30000069bfd5ddfae8006447e64d314f26c90bf9a84843c9ba429e4d9217f25c90af9a84843d542421eac1216f34890a79999800001edec95af77fe53111f085fd1542421e6ad9217f56090b78400000bf3a1f9d6dceb6c48fc9b242feac1216f250908789b405fc2000007fefcffcfcffbfe049eac1216f35090878400000bd8dac6d617b1bc087cd42421e691214f33330000049e78f9434771fe223ea4d314f41509087ab0485bc20000051eb9a3d7647ae6049eab9215f25c90af899405fc942421ead9217f56090b79a84843cd8242de691214f000002def9fc666dddfe223e8a4d314f56c90bf936485fc210f5509087936485fc9b242fe1000002fdfeff3df3ffff026f55c90af9a84843ccccccd112427e00000d9fa35ef3dd784c447d1149a629ea4d314f55c90af8400000edbe1dff997cbac09bd58242de4d9217f26c90bf936485fc2000007fbf5ff7cefefde049eac1216f56090b7999800002ec7c2dbe77bcef111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,17),(2,38)] 0 27 31 0x542421e10bf862deaa1210f31298af9a84843ccd42421eac1216f13680bf936485fd5b242feab9215f56090b78400000ff51afbff8a3dfc49bd5b242fe6c1216f30800000005e657ffabdcb8937999800000e9bc7a9e22ea5f111f36088a7a136485fc1000006fd68dead0bf5a6049e4d9217f080000070e143870a1c398117899405fc9b242fead9217f56090b7aae4857cccc00001b7de3b8ff93f1f888fa8f4c43cd7a229e886bd114f35090878421eab9215f35090879a84843d58242de6a1210f334890a799980000307e8ee3df57aef111f51e98878a84843cd8242de4b9215f45c90af99ae1108a79b0485bc25c22124f35090879b0485bcd8242de6a1210f25c90af9b0485bcdb242fe6c1216f35090879b0485bcd22429e691214f34890a79800003af90e61502fef7111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,17),(2,38)] 0 31 36 0x64d314f4436090b784000003ce9a74f3879c0c487d542421e4d9217f13680bf9b0485bc2000005ebd5af5ead7af6045eaa1210f0c00000b9f76fff71efff91379a44853ccccc00001e59e6ec7d97e57888fa294445fd58242de279211f0c00001ffed777ffbffd9910f936485fc9b242fe6b9215f56090b7899405fd57242beac1216f350908798400000000f0a7851c29ec487c00000f6ec371fb1fd7f888f862de618000033282d66507acc3220f0800001c66e78cddb19b981279b6485fcd7242beaa1210f36090b784bc4c049e6c1216f36090b799a284843cc00001e7f6721fab5f77888f98400000e6be3cd7c59af8c093d58242deac1216f3509087ab6485fccccccc200000000003741aa0dc6243e00000fbff3eefe1b4b5c447d02000007a77d3bf9cf0006243e631114f40800001f99f4efe73f301890f936485fcd8242de6c1216f26c90bf9374853c9b242fe4d9217f36090b79ae4857cd7242beab9215f0c00000003f3efdbbff7f9137998000038748a53ef7eedb111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,17),(2,38)] 0 36 42 0x659114f332988fa2934c53d5b242fe4d9217f26c90bf8400000b7fd39ff6dfef0c09bd57242be1000002bff4ffaff57fe3021f14080bf9b0485bcd8242de6b9215f3330000070dc1f737af6d46223e8a55114f0843d58242deac1216f0843d17242be6ac1216f56090b78600000fff6bfbfedffecc887c210f11585630000066505acca0f5986441e66889213f330843c0000176bc7d95c37079888fa8f4c43d158242deab9215f26c90bf899405fd58242deac1216f55c90af9a244853d112427e6600000dbdd3fcbfcd8aec447cc9a629e10bfa21924453c9b242fe4d9217f26c90bfab0485bc942421e4a1210f36c90bf9a22201109f999800000c7ec3b9ef7fccb111f36e88a7862de6dd214f51e98879b74453c3567a221f2609800001bbee3ffb77fec3226f45c90af86cd14447e4d9217f26c90bf9b74853cdba429e6dd214f55c90af8429e10a7998000030e68a2bef7bef3111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,17),(2,38)] 0 42 46 0x82a1210f085bd58242de18000017d0aee5f72fa03221f13c908f8a84843c942421e26d017f56480878a84843d58242deac1216f150908786000001edfb5fffdbf80c89bc542421e289213f000003d238ff1dc4f406223ea3d310f56090b78a84843d58242de27d016f26c90bfab0485bd58242de66289213f000007db78ff36edf406223e1800001abde7ffb77c003226f52698a7992e4857c4fa02de66600000f9f73eeffddf80c447d1103000007d7c8ffef858006241eab9215f0c00001fc7477bffaf8019137842beab9215f0dba48893c3000007becddf7fefbf86447e2693000005fbd9efdbe7f78604de1800003dfce7fffb7bec3026f26e90a7aae4857d58242deac1216f25c90af9284843c35a2e023f55c90af8600000fcd3a6bb35f9a0c887c2000006a7d53fa9ed4f86043eac1216f55c90afab0485bc542421e1000003ffa0fff637fec3024f55c90af86dd24449e491214f55c90af8a44853d57242be289213f34509087989a4c0000000374ae3eb7f0191379980000068241800004803111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,17),(2,38)] 0 46 53 0x1ab3d110f86acf4443e10afab0485bc542421ea61013f52c809f9134c53d47a621e28d017f55a809f9134c53cc00000400a00010800019000003268057ade50003121f532988f88a800003cffaf7fff58003310f52698a7802dea4d314f22698a789f405fc542421eac1216f00000000200400000006400000737b256fdde000c487c217f5509087ab0485bc3000007dff8ffff4f8006049e449014f51e988792f4053c2000007defcffdfcf8006049ea3d310f15090878a44853c000004040010120200190000024f3c7ca9a38003121f52698a7aab72b189fa904043c85a029ea89016f56c90bf800000808000884100032000002cef9fc6e6dc006243e10b7ab6485fd47a621e10b7842deab9215f085bcc0000008030020000001900000363e8d7bef75003121f4441298af9374053d04a62be425315f52698a78a2484fc0000176fe5dcffbdc01888f842bea4d314f56090b786acf4443e10af842be44d314f26e80a7842be10af842be44d314f2648087842be10af9800003a4e8a599f77c03111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,17),(2,38)] 0 53 77 0x217f52a989fa954c4fc542421e6244d314f52a989f92e4053c542421ea4d314f00000004000000a000064000003a6f1ee7880000c487c217f085fd0000000821442000000190000026fbc779ff00003121f51e9887a934c53d58242de44d314f55e809faad404fcc00000100a0841000001900000307e8ee3df40003121f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,17),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,17),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed17 : checkOwnerSeed 39 17 = true :=
  Free.cover_seed r39 (by decide) top17

set_option maxHeartbeats 0 in
abbrev top18 : Free.Cover 39 (Cert.seedSt 39 18) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,18),(2,38)] 0 0 16 0xa55313f356290b7aa94843d58a6000002d7f3d1fda7efac89bc92a429eac5216f56290b784000000ed517b7592aafc09bcd12a429e660000017febf9ee33f1ec447d4aa627ea3d310f56290b786d11c447eac5216f24a90a7ab1485bd58a42de68a5210f30000003df4f6ffddb3be223e22a000000143a922834000cc000000d78299af00001910789f4847d57a42be4bd215f24a90a79a54853c92a429e495214f44a90a78000001fbaff5fa57dff111f55e90afaaf4857d14a421e495214f26290b7a294843cc000000ffd3bbbf7def7888fa2294843d58a42de4c5216f24a90a7ab1485bd54a421e695214f30000000ff5daffd5bbee223e6861016f2a9800000025cfd7e67c2ef227f340680879254853d14a421e8a5210f30000000ff5faddd75bfe223e180000003fa7fbfaff6f3226f080000001e74f9f3678f981179254853d14a421e60000000febfdff9dd7fc447d54a421e4a5210f300000003f5feffdff3fe223e68a5210f3452908780000000faf77deffdff111f546909f9aa94843c00000003d7fbff7fe7f888fa23484fc92a429e61000000000aa66ced944f126f43e908f800000003aff7feffc77111f4529087a294843c92a429e491014f24a90a79a294843c00000000d7fbef2fecf888f9868c0c447e4a5210f44a90a7800000000a7f7feffddf111f33080000000027f7fd7eff3812798000000002ff7fefddef111f333a1e111f344a90a798000000000ff7feefdfb111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,18),(2,38)] 0 16 22 0x157a42be1ac3f110fa8f4c43d15ba627eac5216f26e90bf937485fc9ba42feac5216f5529087ab1485bd58a42de66ac5216f30800000007777bbb5dcef890f9a94843cc0000383f9761f94da7d888fa934c53c216f56290b7937485fd54a421eabd215f25e90af937485fc200000fdf9dfbf31f7e76049eac5216f2529087ab1485bd5ba42fe1800007ffbefdfeafff7f221f56e90bfab7485fd57a42beac5216f33335290879800007d37aa85a20fc7b111f4445529087ab7485fc314f56290b7937485fc85c258853d58a42deac5216f25e90afab7485fd58a42de61000000019a366cc9b367122f30088a7a294843c00000ccf83bbee7aadf888fa28f4c43d0210f55e90afab1485bc92a429e4dd217f25e90afab7485fccc000018ff87cbbf3fef7888f8a54853d57a42be1800001ffbafdffebff73221f56290b79294843c8980a8800000d9fe7b3fd567fb81279999800001dfdabd7febf8ef111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,18),(2,38)] 0 22 26 0x217f0d61f8887d158a42de4dd217f0da23888fd54a421eabd215f56290b7ab1485bd58a42deaa5210f114282200000ffd6da5efdfeb7e04fe6add217f56290b7aa94843d58a42deac5216f334a90a79a94843cccd4a421e66000013790ad1c232c5ec447d110215f55290879384853c200000e7efdcfd799fbf6049e4a5210f26e90bfaaf4857d58a42de1000000697a4bda4cd2f7121f36290b79a54853cd2a429e6600000f67e9dcc7b756dc447d1158a42de100000410e087042821c3121f26e90bf931485bd58a42deac5216f56290b7aa94843d5ba42feaa5210f24a90a79af4857cd58a42de695214f4529087a294843cc00001ef7d79a894a8ef888f86d11c447e8abd215f5529087937485fd54a421e1000005ebd6af5ead7af7022f5529087998000039ff8fb76effdef111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,18),(2,38)] 0 26 31 0x2b14453d47a621e10b7a1a94843cd4a421e6a5210f3529087ab1485bcd8a42de6a5210f56290b79a94843cd4a421eadd217f56290b79b1485bccc52a400000001f9337f9ffa6c49bd12a429e688d213f00000da7f574340d78ce223eac1114f436088a7a042be83d30000007ac4a0f59941e6241e4dd217f26e90bf9a94843cd8a42de1000007ffa8ff752ffea7024f0800000b73539adc16e6b890fa254853cd8a42de668a5210f0000072bf1d67bcbbb3e223e8664d314f33e908f9b1485bcd4a421e12f130927937485fcd4a421e4dd217f36290b79a94843cd8a42de66600001b7a2b70bbbef7dc447d10215f56290b799a94843c9ba42fe4dd217f35290879840000003ef3ff5bbd6ffc49bcc00001eedc77aef76eff888fa2b1485bc300000f45f5fe8bdffd06241e4dd217f3529087ab1485bc100000f67f9ecdf5d9fee049eac5216f56290b79999800007defa8f6be3f8ff111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,18),(2,38)] 0 31 35 0x451e9887a042be64d314f26e90bf937485fc300000faed4de7f5dbde644de4dd217f26e90bf931485bc200000b7fd9dedfd6ffb6043eac5216f34a90a7a294843ccccc00001ce6435bbf3aee7888fa934c53d104a62be6bd215f26e90bf937485fc50a828c00003cdc979b937372181279af4857cd8a42de12f15013f8400001ff6d3dedabfdb5c093cd8a42de6c5216f35e90af99a94843cccc000036ee16abb57b6b3888fa222a94843d58a42de4dd217f35290879ab1485bcd4a421e6c5216f330000063ff5c6dbdfb9fe223e64d314f56488a7a1b24453cd62423e6bd215f345816211f36290b7ab1485bd5ba42fe6c5216f333529087998000045bf2fd7baeb5eb111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,18),(2,38)] 0 35 40 0x695214f32888a79934c53d47a621eac5216f0da23888fcd7a42be6dd217f0800002eff25dfe73bfcd8127ab1485bd58a42de6c5216f356290b79a294843cc000018f7c39b3f7aced888f8a94843cc9ba42fe6e1214f27090a7aa94843cdc2429e6c5216f33452908798000075fe27777efcdef111f0db918493d0d4a421e8bd215f36290b78200001fcffafd3f9ffffc09bcd8a42de6c5216f36290b79aa94843cc52a429e600001f5feab5fb82f7dc447d1154a421e64d314f368909f9937485fc4aa22de255116f440e200000ffffd9bffdfff3604de10000037edad6dfa6fdb7021f26e90bf9b7485fd54a421e6c5216f36290b79b54800003bfa70dff774f1b89379b7485fcd8a42de8a5210f3402909f999800004de7a9c48a1b4ff111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,18),(2,38)] 0 40 44 0x217f52698a79984453d0216f5529087aa94843d57a42beabd215f0c000017fe47d7af7e9c18137937485fc3688e223f55e90afab1485bd58a42de4a5210f54681a010f152908792f4857d58a42de1b447111fab1485bc54a421eabd215f0da23888fd57a42be2a5210f0da23888fd54a421e628d213f45e90af9a294843d14a421e0000114942884004c40c447d147a621e81087aaf4857d58a42deaa5210f26e90bf92f4857d5ba42fe600001c7f83e5dfbff70c447d0cb2229eabd215f0c00003ffd97efff7ffb1910fab1485bc210f0c00002e9db3f9dd3bf719137ab7485fc210f3333300000bbfa57af75df0c6223e82a5210f326e90bf937485fc9ba42feaa5210f0d70c808fd58a42deac5216f56290b7aaf4857d58a42de610000003b505edd66aab3026f33344a90a798000065ffab43b0af073111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,18),(2,38)] 0 44 50 0x81b221011f842de10b7800000260480c80200032000007a3f4ee6bdb8006243ea4d314f51e988799aa94843d54a421eadd217f52698a780000200020c008a20032000003b7f1e6fa0aa006243e1b447111fa042beaa5210f26e90bfa094c57c9a2021eaa5210f0000073bf1f6efdff006223eabd215f0d61f8887d47a621e82a5210f56290b7937485fc9ba42fe4dd217f56290b7aa94843c84a62beac5216f3356290b7980000706f2ec3fa9b403111f52698a7842deac5216f5529087aaf4857c97a42be44d011f12a80bfab1485bc94a421eac5216f56e90bf86b0fc443eadd217f56290b7ab7485fc52a429eac5216f3300000fa6f550b441f806223e888aa5210f13e908f842beac5216f26e90bf8a94843d58a42de27d211f13880bf89f4847d58a42de687d211f0c00000005f7de7f7fe81913780000199b0777def5503111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,18),(2,38)] 0 50 77 0x14098b78a14c43d49a629ea4d314f52e809f9134c53c000004004000220000190000005bf2ff7ba00003121f52a989f842de0087842fea4d314f52a989f8627e10bf842fe0000009011030020000c80000269fd5d8d000001890f888800002effeefdfe00003310f0d61f8887d0215f22e809f9354053d572027e1000006ffa8fff52c0003024f00000080040880100006400000a57e3acf790000c487c54a421e2a5210f51e9887800000300400c0000003200000c9ff5fe775c0006243e828d213f151e98878000002206008001000320000073b71defbdc0006243e2a5210f1232988f8a94843c51a62de60000000011020000000c800003ef7d47bdf1c001890f842fe1ac3f110fab1485bd47a621e4a609c629ea3d310f25e90afaa94843c89a629e1800005cbb66eddab4003022f56e90bfa8f4c43d54a421ea3d310f56290b79a8f4c43c00000100220400080019000004ce42b4788c8003121f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,18),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,18),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed18 : checkOwnerSeed 39 18 = true :=
  Free.cover_seed r39 (by decide) top18

set_option maxHeartbeats 0 in
abbrev top19 : Free.Cover 39 (Cert.seedSt 39 19) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,19),(2,38)] 0 0 18 0x1a304857c3000007feedf7ffaffdc6443e801214f40090a79004853cc02429e66600000eff9bfbdd57ebdc447cc511038c00000b76b757f6cdfe1913786000005fff8ffff6fffbc88fc99242de4a9210f56490b79804853d59242de401214f56490b799aaa4843cc02429e000006ffd9a9f94f8bfc447c310f15490878429e801214f340090a7a004853c802429e801214f0000007feddd9fb9f7fe223ea3d310f0853d552421e801214f30090a7a2a4843d002429e000000fbdbfbff7beedc447d59242de10a78429e801214f45490879998000003fc6feffdf1bfb111f0853d002429e801214f14480a30000001bfd6dffb67fde447e801214f56490b79004853d002429e60000007fd97bf72ceffc447cd152421e601214f26090af9304857c2501a023f208809fa304857c200000003d4ef5fbfa1de24deaa9210f0000001fecf97ab7b3fe223e8c1215f448909fa004853d18242be8a9210f30090a7980000005f6feffdfabbb111f0853d002429e60000000fdbfbff7fcffc447ccd49e8447cccc00000007b7f7feffcff888f8429e6801214f300000000edfdffbbf5fe223e10a7a004853d110068847cc00000001b7b7feffdbf888fa24484fcc952421eaa9210f3000000002dfdffbbb77e223e66801214f000000000dfdffbff7be223e100000000042a548952a7022f320090a78000000006feffdff9ef111f0800000000162fb07d8bb810f9a08404fcc0000000017e7beffdfb888f98429e610a78000000000feffdfbb7b111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,19),(2,38)] 0 18 24 0x5549087a0421e180000cca0659941eb323220f0800006087043820c10e1890f938485fd59242deac1215f33300001e7fc5f1fbbfb7be223e22200003efef9fdfb7c000cc5fd5ca629e4e1217f5549087938485fc98242bea6e404429eac9216f2549087ab2485bd5c242feae1217f20090a7ab2485bcccc02429e6600003ebbd961f30daddc447d11552421eae5314f41298af9aa4843c9c242fe4e5214f554908792a4843c952421e4e1217f57090bfab04857c200001dff8dbff0b7fe3e049eaa9210f56090afaaa4843ccccc02429e66600002e9bc1d8d131e4dc447d0300001f5dbdfcfe3a000644de291316f427090bf9394853d58242be4e1217f2549087aaa4843d59242de6100000003860e1c1830e3122f093818493cccc0000759b36f7ccedcf5888f8629e10a7a138485fc210f56090afab2485bcc02429e1000007befcf7ef8f7dfb021f57090bf99999800006bbc6faedcfcbdb111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,19),(2,38)] 0 24 28 0x22b2485bc300001ddded7bbb9ef746241eac1215f13a880000fd7defc5f8fbffb026f27090bfab2485bd59242deac9216f57090bf9004853c802429e6a9210f330090a79980000fbdf67e1647f0bf111f457298a7a220600003d77fabfbf5fe00c88fd04a62be6ac9216f2549087840000128e9074a3251d2c487cc2000002c589160c18b166045eac1215f56490b7ab8485fcd52421e68c1215f340090a79800001b4f6e8e38ae37f111f41549087a2b2485bc215f27290a7aaa4843c9c242fe4e1217f0800006ffff3f7b27fffd813f9304857cc802429e666601214f3300000e36e5bcefbb34d6223e8ae5314f457290a78421eac9216f27090bfaaa4843c20000001d00e807003a06243e6ac9216f080000007403a01400e81890f86000001bbf2ffef73edfc49bd002429e8a9210f340090a798000073f62e6eadebb1f111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,19),(2,38)] 0 28 33 0x52a989f8aa4843cdca629e4e5214f27290a79394853c9c242fe6a9210f27090bf9aa4843d58242be6c9216f340090a7999980000db5e6f87b1b6be7111f36490b7a1a44c5bc9ca629e6a9210f35490879aa4843c200001bb76cd9bb36edde045e10000077ffedd7b9bffff027f56490b7ab2485bcd52421eae1217f35490879b04857cd002429e66c9216f333440908f980000fa5f6e4261462fb111f44440857c9c242fe4e5214f144612300001ffd6d9dffbaff0624de100000b99d8cee65733b3121f36490b79aa4843cd52421eae1217f333300000a7725a5dfbff5b6223e2a9210f3549087ab94853c9ca429e6c9216f27090bf8600003dfffaf5ff7fffbc88fccd52421e66c9216f3300001f6eed70fbaee7fe223eae5314f57298a7ab2485bc9c242feac9216f2549087ab2485bd5c242fe6a9210f40090a7980000dbf76de9fcdfbfb111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,19),(2,38)] 0 33 37 0x413c88b7a1b8485fcc4a62be6d5213f36a909fab04857c9c242fe100000daff6b5fed6bfdf024f25490879b2485bc98242be6c9216f080000189cc4e62631399890f8400003dbbeab77d76efbc093cd9242deac1215f3404909faaa4843ccc00005d27b1a1ca5f8db888f9b94c53cc82229e86e5314f0857d04a62be6e5214f36490b79b94853c210f0c00003776a6f76eeddf191379394853c9c242fe4a9210f36490b7840000076e3b71db0edc7c087cdc242fe100000ca7e41f29d94fcb021f40090a79a2a4843c802429e66000030e40a633f7e6e6c447d115ca629e8ae5314f57290a79394853cd8242bea2d524427e6c1215f27090bfab2485bd59242de6c9216f36490b7ab2485bccd002429e801214f3333000019668d59ea3ab58e223e8ae5314f427090bfab2485bccd52421e66c9216f57090bf999998000073f56d6dfc9f8ff111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,19),(2,38)] 0 37 43 0x843d0cba229e8180000fff66fbffdffec3221f0843c9ca429eae5214f57290a78421eac9216f0853ccccc00004dbf3777b0e7561888fa1b94c53d0c216f41298af86d524447e4a9210f2549087ab2485bcdca429eae1217f56490b79b94853d5c242feac9216f333355490878429e66000024b7d9a9e84e888c447c314f52a88a79b94c53d4aa229e6e5214f27290a79b94853cdca429e4a9210f37290a79b94853cd9242de10a798429e66000018ff8bb3377b674c447d147a621e4e1217f27290a7ab2485bd552421e10a78429e6180000000dcfeffddbbfb226f00000f7fe1bdff9d77f6223ea3d310f31e98879394c53cdca629e6c9216f0c00006e74b3f7dce9ff191379b04857cd9242de2a01314f381a3000013ffecf567bfddee04de6c9216f37090bf9b2485bcd8242be6401214f40090a7980000fb4b656b5c37bff111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,19),(2,38)] 0 43 47 0x222aa4843d5ca629e825315f27298a79394853c9ca429e4a9210f56a80879344043d5c242feaa9210f57290a7aaa4843c314f554908799980000ba6f07634cc7803111f40c00007d2b67bdfe5000189378a04847d09ca429e281211f27290a792a4843d5ca429eae5214f30c000000ebd7bf7efdf019117a24484fcc0000759b36f7ceedc01888fab8485fd4ca229e18bfa89000007bfbef7ffde0003314f57298a7a1b94c53d552421eac1215f0c00007ff9b74ffef778181379304857c36a92223f27090bf8600003ff2fb9ffc7fe40c087c36a92223f0c00007f3df7e7fefcf818127aaa4843c98242be2a9210f0daa4888fc36a92223f56090afa8b549109fb0f5043d8242beae1217f15490879ab2485bc552421e66610a780000284b22622022303111f440857c210f56090afab2485bc50202fe100000001800c00400303121f56490b799980000ebbc6faeddfcb83111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,19),(2,38)] 0 47 55 0xaa4843d5ca629e10b79394c53c9ca629eae5314f300000044000400000006400003237dbf3fd50000c487d09ca629e8ae1217f154908780000040082100000003200001a7eedbdbf980006243e2a9210f27290a79394853d5ca429e2a9210f57298a7a8f4c43c214f0853c0000000040080000001900000fbdf67e36470003121f57298a7a0600003d77fabfff5e000c88fc88a027e4c9014f0daa4888fd59242deae1217f0c53cc0000520840282000001900000194f6e8f38a8003121f1549087842de10af842dea45010f26080a798629e0000210020840000000c80000385b96f3feec001890fa2aa4843d4e202fe4e5314f5549087ab94c53c214f00001080104208000006400001adfcb1bae7b800c487d5ca629e4e5314f27298a7842be18b7980000080100200000003200001e77c5f1ffbfa006243e22200003ef6f9fdff7c000cc5fd5ca629e4e1217f55490879394853c98242beae5214f27290a7a8d404fd04a62beae5314f57090bf8429e18a79980000facf6587dc36803111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,19),(2,38)] 0 55 77 0x429e18a78629e18a78629e18a78629eae1217f0c53c314f000000040001000000064000016d79bf1ec00000c487d59242deae5214f22c80a79394c53d55a023e2a9210f000000240011b3000006400002e97db989840000c487c215f27298a7ab94c53c000046034168000000190000053b92d2efd80003121f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,19),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,19),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed19 : checkOwnerSeed 39 19 = true :=
  Free.cover_seed r39 (by decide) top19

set_option maxHeartbeats 0 in
abbrev top20 : Free.Cover 39 (Cert.seedSt 39 20) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,20),(2,38)] 0 0 18 0x934c53d47a621eaad210f256908792b4843d59a42de12d17011f9314857d18a42beaad210f3000006f7ddf25f4f6ffe223ea3d310f14e90a7a042bea4d314f56690b78421e2853000001bfddaffb77ff0644de10000017ffefd66bbfffb026f26290afab3485bd58a42be668d114f000002269dfbaf76eefe223e27d310f56690b79ab14857d18a42beac5215f333000000ffddfbfc79adfe223e295213f56290afab3485bc99a42de4c5215f26290afa2b4843cc000003fb33ebfde7bff888f9933485bc98a42be10000003fcefff9bf7f3f024f080000001e44ebbdb899d8137998000003feef5fbbf73ef111f142908f99a2b4843d55a421eaad210f0000003dddfbf77f2ffe223e8ad210f46290af9314857c200000004f5f27b793dfe047e811010f46290af9a0a70310a78000000fe2fddfbdd6ff111f355690879840000001ec3f63eb1bd8c087c200000000102040010206045e0000001fbaf7fefd9ffc447cc34a0e223f080000000952a548952a5811780000003eeedffbff7ff111f0c0000000f377efdfbd6191178400000003ebf37cfe6fbc093ccc0000000f77effdff9fd888fa214847cc95a421e885211f0800000001f3e7cd9f2e7811792b4843cc0000000577eddcffaff888f9a2b4843d15a421e88941c427e00000001bbf3feffdbfc447cccc0000000177effdffbbf888f999800000000efdffbff7bf111f344a909f9f13088f84000000001af5bedeb7bc093cc2000000000dfbff6ffbd604de000000001bf7feffd7bc447cd13a429e89d214f080000000006ff75fbbf9810f8000000002fdffbde7f7111f333e26111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,20),(2,38)] 0 18 24 0x8aad210f080000f7bb747bed77e818937939485fc58a42be4e5217f56290afab3485bd59a42deacd216f56690b784a824249e66ad210f300003edfd8e3d17f4fde223ea3d310f4441298afaab4843c300003fbb7dfbfd76fe0644de6acd216f27290bf840000795ffb2bfae57ffc093c9ca42fe4ad210f35569087ab3485bcccccc0000fa657687f5372f5888fab74c4fd52a427e84e5217f27290bf939485fc300003ffdddeffe7ffb86443e4e5217f27290bf939485fc300003ffdfdcffe7ffbfe443eacd216f080000055b777ed8a6fef89379ab4843d15a421e6128050927980000e7e262dff3d763f111f56290afab94c53c53a429e2ad210f5569087939485fc9ca42fe4e5217f0800007ffeb6cffcfd7d981378600003bfff9ffde7fff7c88fcccd15a421e00003cf598f7de3eddfc447c53a429e1ae43110f8a74853cc5a400001edebbaf7cbd7f0c09bc200000ff5f5fbbf4beff604deacd216f56690b79998000033feefdbfaef1ff111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,20),(2,38)] 0 24 28 0x22042deaad210f556908786000037fdb8676efbf80c49bc300003fbf94ffbf7f3de644de4e5217f56290af8400001d3ce9e74e3a79dc087d5ca42feac5215f56690b7aab4843d5ca42fe66ad210f33321088a7998000174beae9c83ba1eb111f16290afa2ab4843d55a421eacd216f27290bfab14857c9ca42feacd216f56690b7939485fd59a42de4ad210f56690b7ab9485fd11283884fd59a42de100000007ec7f6bbb4fdb121f096878493ccc00006b7d206c7deb3cf888fa2b3485bc300003f31f9fdee63000604deacd216f45569087aab4843c9ca42fe4e5217f56690b78400004dfef3b19afdef7c49bc2000001b60db06d036c1e043eacd216f56290af9ab4843cccccc0000ea1f7266b9ef3cb888fa221ab3485bc200000c4e603313189cc6243e4e5217f56290af99999980001d3fee9ddbae37df111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,20),(2,38)] 0 28 33 0x217f56688a79b34453c216f436690b78400001dfcebe77e3bf80c487cd5a421e4e5217f27290bf9b3485bcd5a421e6ad210f35690878400007fff6beefefffb5c09fcd9a42de10000070e1c3870a1c387022f35690879b3485bd58a42be666600004d668bc0ce3bd5ec447cd8262dea4d314f451e980001e0a66bc148c0003120f36488a79ab4843cd8a42be6cd216f080000ffbf84edfd7f19d8937aab4843cd9a42de6ad210f57290bf9b3485bcc2000000023951ca0e4476243e1800000004e7dffbf9eff226f3300000a7fc9b92f7e6cbe223e86a9316f40857cd5a421eac5215f35690878400006fbbb9f376beeefc093cd5a421e6ad210f356908799999980001577aef4f93b97b7111f52a989fa8f4c43c55a421eacd216f56690b79ab4843c9ca42fe6ac5215f33456908799980001d3fc6bd7f3ef68f111f4451e9887ab3485bc300002cfd65eb3f59f806443eacd216f3569087ab3485bc200003ff37cf07f66fdee24de66ad210f36690b78a270310a799980001b36aafdbfaaf1ef111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,20),(2,38)] 0 33 37 0x20600007dfb7afff6f8000c483cdca42fe10af939485fc210f30e980001fdbce3fffb79c43226f36290af9b14857cd9a42de080001feef2bdde3fbbcf024f56290af8600007ffbfadfdefff7fc887cd8a42be66829c0c429e6600003cdd0a775ef6da7c447d1147a621e4e5217f27290bf8400007eef9b1efcdfb60c49bcd9a42de6cd216f25690878600006fbbb97776beeefc093cd9a42de6e5217f36690b79b3485bcd9a42de6666600002dfcba46e66fc6dc447d0cc4a62be1087860000070e183870e1c30c48bd59a42de100001f6d7eedafbdb5ff024f56690b7ab3485bd58a42be8ad210f3300003afd9cdb3b7fef5e223ead1114f36888a78600005bbbb3d7b677ef0c49bc9ca42feac5215f35690879a2e0f108f9b3485bcd5a421e6cd216f36690b79980001b7fea71ebabf7fb111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,20),(2,38)] 0 37 43 0x14ba229eaadcac627ea3d310f27290bf92b4843c95a421eacd216f080000efef75fdfdbfbe18127ab3485bd55a421eae5217f46290af9aab4843cccc0000dbdf57c86d6d1e1888fa964453d47a621e6cd216f40857d55a421e4e5217f36690b78421e28530000353ecdafea7dff0644de4e5217f27290bf9b9480000bfff96effdfffe1813fab14857d59a42deac5215f312698000000036ffef9dff63226f00003a248cdbaf7eeec6223e655114f32a88a7862de180001b5fc036bfa26d43120f36690b79b3485bc300003ffdf5ebff7ffbe6443eac5215f36290af9b14857c93a429e6666600005d7fab37b4e75b8c447d09ca42fe6e9214f27290bf8421e6c5215f27490a79ab4843cd8a42be6c5215f37290bfa2b4843ccc0000fbf023eafdefbdd888fa222ab4843c50a423e6cd216f36690b7992b4843cd9a42de6c5215f37290bfab3485bcd9a42de6aad210f406909f9998000136eea7cea3ad6eb111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,20),(2,38)] 0 43 48 0x147a621e88aad210f0c0000feedf7effddbc0191379ab3485bc972423e295016f54e80b790d404fd59a42de6aad210f14a909f9980001f4caed0fea6e003111f1529887aa5484fd104a62be4e5217f41298af939485fc9ca42fe4e5217f41298af9094c57c3000001f5eddfbf7af806445eaad210f0c57c000073f1316ffdeba01888f862dea69114f40c0000f3d977efb0f0001890786d92c447ea3d310f51e988786000077ed2bffeede580c09bc55a421e4ad210f25690878ab4843c4fa02fe1800017fe7ef9efbdfe03026f56680b7ab14857d55a421e180001ffe7ef7fbbffc03221f56290af98ab4843cccd15a421e8ad210f442908f8000124b6ac0e2a8e003111f436290afaab4843d58a42be2ad210f5569087939485fc9ca42fe4e5217f14280bf86d92c447e66600003cf498f7debedc0c447c210f35498b7a042de108784000075672b3d58eace0c087c210f0d80e808fd59a42deacd216f356690b799980001b1bcef9bfaaf183111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,20),(2,38)] 0 48 56 0x52a989fa954c4fc9d2029ea55313f0d212809fc000024088010110000190000197ce8fd3d980003121f52a989f8ab4843c010f1569087ab14857c0000040082100000001900001c3fc6bdff3c0003121f41e9887a8f4c43c017f57290bf98ab4843c0000220880100000001900001b36aafdbfaa0003121f085bd55a421eaad210f0c0000f9ffd77ff9e80018127a8f4c43d5ca42fea3d310f41e9887980000880101206000003200002e17d5d3d0760006243e2c5215f45569087aab4843c216f556908793a4053c216f085bc216f56c8087842de8a95213f0000000010400001000640000353e90367ef4000c487d10c36c96223f0c0000335e0266bc140019107ab3485bc300003d9b5dabfb76800644dea39010f5728087ab3485bd55a421e0000200000840002000c80000a25b7267bdfa001890fa28d4043c215f33000001802044000180064000074dfba777eb8800c487d55a421e4e5217f56c809f92e4047d58a42beacd216f51e9887ab3485bcc0000040080100002001900001f6bec71eabfa003121f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,20),(2,38)] 0 56 77 0xab4c43d5ca629e00bf9344053c9ca629e4e5314f14e90a7800000000480100000032000016ffd4e3d7000006243e2ad210f22698a79134c53c017f22698a79134c53c36c96223f0c53c0000013220464000001900001359a2f433800003121f1429887a934c53c3000036fbfddffd60000604de285310f55690879164053c56a62de4c9014f1509887a2b34c47c000010001002000000190000013fe4dc97b00003121f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,20),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,20),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed20 : checkOwnerSeed 39 20 = true :=
  Free.cover_seed r39 (by decide) top20

set_option maxHeartbeats 0 in
abbrev top21 : Free.Cover 39 (Cert.seedSt 39 21) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,21),(2,38)] 0 0 19 0x62fe88add213f30490a7a2c4843cc962421ead1216f08000003d9367b234f64f8127a04484fcd0c0000000006fffb7ffd9909f800000ffdabb3f6beffb111f12698a7a8f4c43d59242beac9215f08000003ffe47ff98fffb8127934485bc99242bead1216f56490afab4485bcc20000000619b0cc864c36243e600000aff7987fd1ebf7c447d0542429eac9215f26490afa04484fd022427e66811213f000000ffbdf7faf6c7fe223e868b1210f308909fa04484fd022427e811213f55c80b7a04484fd022427e811213f408909faac4843c000007bee797296f3ff888f8421eac9215f408909f9324857d022427e666000001fe7baefdfbbdec447c215f0c4bd62421e4b1210f408909fa04484fcc20000000154dfdeb6a9be24de000000bf7be7fdf9b7fc447c213f3346490afa2c4843cc000000fcf7dfebed7ff888fa2282718a790a00000007fefbff7ddfbf213f080000005f67fbe8fe7d9812798000000fdefbff5fcfff111f5589087aac4843d022427e411213f5589087a04484fc0000003eb7dfbbbf3ff888f9a04484fd054028853c0000001ef7dffbff3ff888f8427e489211f444908fa224847c0000000ef7dffbff57f888fa284853d022427e100000000febfff57fdfb024f300000001bdf7feefdbfe223e6811213f408909fa04484fcc00000002f6d7fbff77f888f999a224847c00000000f7dffbff5bf888f99a015088f99214053d022427e811213f000000001df7fefddfb6223e10000000006f9ee7effe3026f325090a78000000006fbff7fe7ef111f330490a798000000002fbff7f6ff7111f33444908f8000000000fbff7febfb111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,21),(2,38)] 0 19 25 0x313f56e989f8421e180002f9ddeffdb3bff83226f546e12213f258908793a485fd59242be6660000f3fe3b8fedfdbdfc447d149a629e189fab74c4fd15ba427e4e9217f56e980003dfcdefe7d7f3f83223f0c0001edff757fcbfffa19137ab4485bd562421e4b1210f08000076ffb78ce9ff7f18937aba485fcccccc0000a772725debff5b5888fa2b4485bd147a621e825315f0c00009fdeb3fd33bd7418137934485bd59242be4e9217f536a06300007c5ffd97f8bfff2e04dead1216f57490bfab4485bd59242be6ad1216f56890b7980003ed2dc5ad60defff111f56e989fa0aa4c5bd5ba627e23d310f56e909f9934485bd562421e82600007ff7fb9ffcffeffc847cc200003ff5d4ff2e7faeb604feac9215f56890b7ab4485bcd022427e6811213f3300000da7bd479c571bee223e8864d1216f356890b799980000cffde7b7f5fe7f7111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,21),(2,38)] 0 25 29 0x2b4485bd147a621e84e9217f56890b7ab24857d59242be4e9217f25890878ac4843d5d242fe610000005ef6f7b73cbdef121f408909f999a04484fc0001d66cd3dd3bb73d5888fab74c4fd5ba427e180000dfedeab9b7dff03126f56490af86000037fbfaae6df7fd5c49bc9d242fead1216f56890b7aba485fd5a242dead1216f408909f984b844249e660000fbdf73e3647f0bfc447d49a629e82b1210f41298af93a485fc9d242fe4e9217f27490bf840000993260c991264c9c08bc962421e4b1210f5589087aba485fd5a242de661000000077effe77eebff127f3333000065fab9c2cabbc73e223e8acd311f15890879842deae9217f0c0000ddbea3fdbb7f5419137840000102040810004080c08bc962421e6b1210f56890b7ab4485bd5d242fe6d1216f56490afaba485fd5a242de66666b1210f444908f999800024b7dca9e04e88f7111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,21),(2,38)] 0 29 33 0x2b74c4fd115ba627e6c9215f0800007bf2d79ef8f7e41890f9ac4843cd9242be6d1216f35890879b4485bc2000000dfad13f4a37eb6049e6666600009b7e7aef61ceaf7c447d1592229e810af9ac4843cda242de6d1216f27490bf8400000ec87243b01d90ec487cd62421e6b1210f552400007bf7fdfbdefdff7e427e666080000000befce77d7dff026f333000074df94735efcd95e223eadd313f085bd47a621ead1216f56e909f93a485fd5a242de100003efffebafd7fff77026f080001ffffd7e7fbffbfd8137ab4485bcd9242beae9217f35890879ac4843ccd62421e6811213f333444908f9980003e97de9898518beb111f36e989fa22b7484fd5a242de1087860000feff7b79fdfffe0c89bc9d242fead1216f3408909f99999800038fd1e7b7f6e27ef111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,21),(2,38)] 0 33 39 0x15ba627e8a3d310f56e989fab7484fd5ba427e4e9217f27490bf93a485fcda242deac9215f36890b799b24857ccccc0001b6bcf38f636d7cf888fab94c53d09d242fe4e9217f27490bf9b4485bc962421e6c9215f36890b79860000001fdafeddffbffc89bcc0000f7fe51dff9d77fb888f842fe8add313f11300007fbbfd9feeff0006623ea3d310f558908793a485fcd62421e6b1210f258908793a485fd5d242fe6b1210f080001fcfdb69fb3f3f6f8127ab24857cd9242beab1210f333408909f99980002e9bc4d8d331e4df111f455e908fa094c57cd62421e4e9217f35890879ac4843cda242de6b1210f36890b7860000001fbb3efdfbb7ec88bcc0001b7eed35bf9bf7f7888fab7484fd15a2229eab1210f0857d5ba427e825315f56e909f9ac4843c210f0c0001f9aef7bff35ffc18937ab4485bcd62421e6b1210f080001fffdd31ffbfbb6b81379ac4843c200002ffefdce5efdffbe04de6c9215f34589087a22211108f99800030e40ae33f7e6e6f111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,21),(2,38)] 0 39 44 0xadd313f4084fd4c2229e4e9217f56490afaac4843d5ba427e285016f56890b7ab7484fd5a242de2a1214f3084fccc0000c7fcd599bbdb381888fa974453d47a621eadd313f56490af93a485fd59242be100001dbb66eddb376ec3022f36890b7a0b405bcda242de6e9217f37490bfab24857d5a242de668a1214f300007d7798c3ee1b5b86223e64d314f437490bfaac4843c300007d7fe5f3faffefc644de6c9215f558908799aac4843ccccc0001b3feb7defb8b1d1888f9b4485bd10dd242fe8add213f56e909f9ac4843c9d242fea2dc24427e4b1210f36890b7ab24857cda242de180003ffdfaeff77ffbf3221f0800003468d1a3428d1a181179b4485bd59242be6811213f55890879980002e93d8d0e52fc6d3111f1589087a22b7484fc210f56490af9b4485bc200006fbee9f7dcbefbb6049e100003a5c1c2e0e17074b023f36890b79999980003aef1cebb77f2f6b111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,21),(2,38)] 0 44 49 0x52698a793a485fc9d242fe180003bf3eedfbf7ef003222f26e989f92f4047c00011881042200008019000014ea4e4bbf7fe003121f456890b7a28f4c43d04a62be825315f144908fab7484fd04a62be225315f41298af9094c57d5a242deac9215f356e909f8a24847cc0001f686e2d6b86f401888fa2934c53c317f0c4fcda262deadd213f4455724e314f368980003fae0ef7ff5f1c03226f0843c4014f500007ffdb5fffeebf806621eab1210f56e980003cfefa7fff3ffc03223f41298afa094c57c9d242feab1210f0c000172e5c3972a5ca018117aac4843c300004589142c58b16006045e425315f56e909faac4843d5a242deadd213f56890b7999a934c53cc30000000dbdffdeffc806447e66000041a021884151800c447d5ca629eadd313f415498b7ab74c4fcc7a621eadd213f356e909fab7484fc54202fe6add213f56490afab7484fd5ba427eadd213f3084fcc213f300000da6bd479c571806223e1087a22b7484fd5ba427e6108798421e10879999980001cfd1e7b7f27e303111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,21),(2,38)] 0 49 56 0x189f842de189f8627e109f8627e29d316f084fc313f084fc562421e189f98000002000404008000320000792fbd3130a00006243e2b1210f56e909fab4485bd5ba427e60000080182100000000c80001c7e8f3dbfb60001890fa2b74c4fd5ba627ea69013f26680a78000003204801808000320000749b34f7ceec0006243eadd313f085bd5ba627eadd313f085bc216f085bc216f51e9887842de10b780000000020000000003200007d6fb9f1b23e0006243ea65311f124662317f51e9887ab74c4fd562421ea3d310f55890879374c4fd5ba627ea3d310f56e909faac4843d5d242fe618bf8627e0000000810022000000c80001b2c2c31abaac001890fa934c53c562421e610b7aba485fc35e8a221f56e989fa8f4c43d5ba021ea3d310f0857c215f0857c215f56e909f98000100000400011000320000494fb953d09d0006243e189fab74c4fc210f56e989fa8f4c43d47a621e4dd313f51e809f980003cf78ee3ff7f6003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,21),(2,38)] 0 56 77 0x57298a7a9a404fc558a027e0000200810020000000c80000b7eed3dbf800001890f842fe10afa042feadd313f27298a7aaf405fc217f085fd5ca629e00002c0580300000000c8000107205719fa00001890f8629eadd313f22698a7a00000100600407000003200004dbf3d77b0c00006243eae5314f084fc50a621e4dd313f0843c8c2029eadd313f26e989f9ab4485bc00000000810020000019000018fd8a9bbb700003121f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,21),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,21),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed21 : checkOwnerSeed 39 21 = true :=
  Free.cover_seed r39 (by decide) top21

set_option maxHeartbeats 0 in
abbrev top22 : Free.Cover 39 (Cert.seedSt 39 22) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 0 12 0x53a427e8b5210f40690a792d4843c200000002c58b142c18b6045e10000000264c992264c9b022f340690a78000000fa6e7feefdfeb111f0843d16a421e100000003767ff636eeff026f080000003745ba65d36e9810f8400000010e1c3830e1c3c08bc34e16223f0d385888fd16a421e61d300000000f5fffdbfc9fe44de80d214f0000000e7cebfdfe95f6223e1087a234847d11a423e88d211f0c0000001f92ecd7e6bf3910f9234847c200000004489120448916045e8b5210f350900000000327fbcee66ff126f40690a7800000033e75feff52fb111f44e909fa2d4843d01a429eab5210f12a980000001fef7be77fbff226f45280878400000007b8bde1ef2f7c087cd01a429e000000069b9ffbbf6fac447c53a427e815213f0800000001830604182078117a2d4843d16a421e8b5210f0800000001224481122458117a0a313108f80000000bc77feafddfb111f45290a7a094847c200000000c58b142c58b6045e1000000006ecef6f3de9f026f3000000007daffdffbdf6223e1000000003e9bbef3777f024f30800000001f3ff97fcfbf810f927484fd13a427e888c4c423e00000000fadfe3ff7dec447c20000000039eff53dfe66049e1000000001eff3effe7bf024f09508808fc2000000002cddb976ed5e045e210000000016febef5ffaf021f340a909f800000001ef7b47ddfbb111f0853d02a427e1000000000ee4f627b91f021f080000000073f7f77efef81279a294853c214f0000000009effddf9fb6223e10000000006b7feffbf6f026f40690a7a034853cd02a427e000000001bdbfbfb7fac447d04a423e80d214f20690a7a05484fc0000000016bff7feff9888fa05484fd01a429e40d214f410809fa05484fc81a429e40d214f40a909f8000000000f5d6dfdef3111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 12 16 0x22ad4843d5aa42dead5216f0c0000035d92fcd7e6b81910f935485bd59a42be1b3291000000dff2f7fabde7ef036f56a90b784bc4c049e44cc64023e1800000dfeefbfcfd7fbf024f0d385888fd16a421ead5216f45a90879a2d4843cd16a421e666815213f000001ac7d2e68e12b16223e180000062848b162c5803222f08000001ffe53ff5a7ffb812784000000b9d1ceaa7173ac087c99a42be1290f011f8400000064c9932248993c08bd16a421e8b5210f0c0000007ef5fbf7e6dfb911799a14453c000003fdf5afc796ff9888f840000007efb9f9afc000c09bd56a421e421010f13e5e20000001e5dbbf03cbe0604de8cd215f46690af923013108f908a0000003f7ef7defe7fef016f25a908792d4843c99a42be8cd215f56690afa2a4857c9a40000003efbfa8b7d7ffc49bcc0000007de49f55daffd888f8a7484fc30000001f3d7efdfb7606445e1000000079e3cf8e78f3f021f0d385888fc017f005fd16a421e18000000fdebf7efd9bf7222f0800000002a39514a8c55890fa22313108f998000001f3eb7bafb9b3b111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 16 19 0x4aa627ea4d314f085bd119a42be108786000015fedae3ebbfbc0c89bd5aa42deacd215f26690af8400001adfeb5bf9ab7fbc093c200000fff9dcbfddf3f9604dead5216f55a9087ab5485bd56a421e61000000044a3a248d12cf023f3333333340a909f800004573857de8e804b111f4085bd49a629eab5210f51e9887a28f4c43d59a42be2a53000003f90d7f21efe406049e1000001fdf6f76af3efe3026f56a90b7a05484fc2000007defdaf7dadff5e04de1000000993264c893264f022f0c00001ffb77bff7b6ff78137a2d4843d5aa42deacd215f56a90b7a334857c300000017fdbffdefaffe443e66666660d214f00000203618cfd0f8f06223e28a89462fe8a55313f41298afab5485bd5aa42de81d3000002df55feddb7aa0644de288c246000005dbb95fdba7fa0c89bd43a6000005bfcbefeb6f978c89bc99a42be815213f56a90b7935485bcc124000006fef3d7f9edefac09bc96a421e8cd215f56690afab5485bc99a42bead5216f08000006fff0dff71bfff8127ab5485bcc56a421e269c2c427e6664a5214f30690a78000007820a382e38d1b111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 19 21 0xa9d213f414898b7a2b5485bc210f080000ffdda6f5f5bb58181379334857d59a42be4cd215f55a9087935485bc96a421e180000e7ffed7dcbfffaf026f56a90b7ab34857d5aa42dead5216f56690af9840000000489122048112c48bcd16a421e6660d214f000033e408ceed1a95b6223e2a5314f52a989f842bead5216f53641e300001edf7579fdbfea0644dead5216f0d4838893c9aa42dea6e404600001eff73dfea7bfdcc093c300001fffccfafdbf9df604deacd215f0800007ff9f7fcf6fe7ff811f86000027dbfbff4b37fffc09bd5aa42dead5216f56a90b79840000000183060818306c48bd16a421e601114f3330088a79800005df1ad4d654dca3111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 21 23 0xae5314f56e989fa222222b74c4fc300007cd7e4bf34f98006443e4ed217f41298afabb485fc50a600005ab640ceb16e880c49bd5aa42deab5210f0c0001fbbf4713f37e9e1813793b485fd59a42be4ed217f56a90b792d4843c2000067f9fdefccf3ffde04dead5216f56690afab5485bd59a42beaed217f57690bf9ab5485bd5aa42de6889c2c427e12805092784a014249e6b5210f333314263e110f30488a78000000c20018a23841b111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 23 25 0x457298af8af4443d4aa629e88a65312f425e98bf9ab4457cc4a62de249010f31298b7820001fefff3ffabfdffec08bc100007acca0f59141eb36041e1af03090789a2f030887a014c5fcdca02de6d5116f36a88b7901445fcdaa22de1000007ff1effe2effc7f125f095858497c16682025f22288bfa1f445fcc0a221e6b1017f10288879ab4457c80000a83581b1506b03780bfab94c53c5aa42de8281316f4415498b7a2ad4843c30000fcd7e4bf31f98006443e4ed217f41298af93b485fcc3a60001fbf2f8dfe3df940c09fd5aa42deab5210f26a90000345c6ae868b8dfd3126f27690bf9334857c9da42fe4ed217f55a9087840001effbbbd7d3f77fac09bc9da42feacd215f56a90b7ab34857d5da42feaed217f36a90b79a35485bd5aa42de610000001feaeff4f7bafb123f0c0000007f77fb67fefff9137840000001ef8f7e3bf3dfc487cd6a421e66661000000000effecfaffdf126f11e88878000400c20018823841b111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 25 28 0x2ac4453c45562229e8665312f55c88afa060001fefafbdf5bfbe00c497cc52229e625316f31e9887a00405fc10000fefffd7fbdbfffde049eae1116f57088b7ab8445bc55c222de080007fff5effcafffd7f025f04000335e0a66ac14cd798107884b84424be1800005fbf6efdeaf7eff123f20298bf99ac1508a79b2405fd0fa22fe611110f41088afa104447c88904222be0001914a38232294784c05fd10547a621e62f15c229e0887ab7445bd1158a221e263d310f40298bf820001ffbff9ffabff7ffc08bc416636025f0580e8093d00a62fe0af13012fab7445bc3620e120f135626114f56e88b7ab7445bc900a62fe689010f40688879ab4453d00a62fe41000000007eff6effecff125f10688879834857cc3a22be0001564c81c2a899038c05fd11094aa629e08b79b34c4bd56222be269010f0443d44a62de6b1115f156c88b7886c014241ead9116f040003fef7f7deb7fbdff812f82d844041e2ad9116f526412010f0800037ebbf5df86fd77f8917ab6445bc100001ffefdf7edbffdfe045e1aa11092789ad405bc010f044bc9062225e831112f240c88af880000860de8110c1bf03017f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 28 30 0x12b94c57d1104f2021eab9114f31e9887860001f5dbaafd73ebb00c48bcc8202de471317f31c80b7923445fcc4a62de1b40d0907a9ba0108b7820001f76fd9bd7afdfbbc08fc416c22020f17080b7a9340d0887aa3a0108b7892e01008791b445fc200000a7fd1fe9dd4ffa6245e0800000fff6ff3efdffef022f0970c8493c20000007fddfefdf6ffbe245e419110f44688bf9b04457c832221e601116f4208897a0a4457d01a42be00009158099522b01b2c05fc017f44040001fbf7e7dd9770001811fab9445bd0c4a22beacd110f157288b7a06405fc35e26125f31e988790b30b08878904043d519858443cdca22de1b30b0907a014c5fd00a62feae5116f57288b7888021e12d17092792054443cc2a221e805117f131288af8221e483d112f41288af8000556800a3aad00347017f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 30 32 0x456c8887a08221e8863d310f31298b798e405bcc6202de8080007feffe7dfaffdfff022f40c80b7882cc6c04be1b01d092782bc4c04be2ad9016f51780a116f057008083c80a62fe12c0b09179aa405bc442221e1000000044a89702e25c7121f40488b78a0c4457c2000000001512e05c4b0e243e08b78a054853c000241bc9284837925180bfab94c57c017f440d78d8493d0c6a229e63d310f04c868097c491a878443d0436a1e120f30c80b7a014c5fc36a1e120f157280b786000129f94bca6a53f29c48bd00a62fe180000fff7efafedffeff022f140288b784000001fd5beafb53fabc48bc10000007ff9fdddfefff6045e41d110f36288afa0b4457c016f0043c505a22be6a5215f10e888780001ce9028a38d20517017f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 32 34 0x122934057c55da22fe823d310f432480b7a09238150887a04445bcc2222de0b621012f82d844041e611116f40888b7820001f7efdb9b7afdfbfc08fc30000aff5fcafd5faff5e043e6d5016f0800007dffd7bff2f7ff7892f8400000efff9dffbbbfffc497c44010f36888afa0a4443d02222de251112f41c88af88a4443d01a42be241114f00008ac06ca91580d95602fe88a3d310f36688afab74443cc6202fe442639016f224898bf891f445fc44d1b898443c10000fffebdf7d5fffafe04be1b11f0927aba405fc2623e124f0c00003ffbf7dff67ff7f8917a03445bcd8a229e18000007f5efafed6febf122f41a88afa03445bc016f0800000003e7cf973e5cf891f8894443d07a229e80d215f241288878000752248d0ea4491a3017f = true := by decide +kernel
  have h11 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 34 36 0x8aacccc625e486c1112f37488879119a4043c890494222fe2a45010f0c0003fb6af29fd357f4f8937a014c5fd5ca02de0ae11012fa06445bd00a62fe080001ffffadffe7fffef025f30c88b7a06445bc10000077fb8aff55dfeee04be26d9115f0043cd4a02de231110f080000002bf6fd77df2ff892f8225e1000000006cdbb66edcbb123f44e90a7a104457c0002480610fc900c31f80bf9122b94443cce262fe88651016f432480b7a8f4c43cc8202de625316f40a88b7860000fdf7ebbf79fbefcc48bd02a22de080005fb6fca7ecbf6dfb022f40a88b7a05445bd49c8b8443c4d1788804bc80a62fea8e45c221e1000007bcfce7ee2f79fb122f135a80b79b54457c2000000effdddfdf9bffe24be43d117f40a88b78a0f4457cc7a22be89d214f11e88af8000158060af2a00c15f017f = true := by decide +kernel
  have h12 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 36 39 0x6e1114f435498b79a04c5bd107a621e6ed217f0de298893d59a42be180007f7f3c7ffefe7a03226f0c00039aedb37f35df7018937ab34857c9da42fe6d5216f0c0003fbf9c3fff7f3df99137aad4843d5aa42de80930000efbffcefdd7fffde04deaed217f46690afabb485fd5da42fe6b5210f36a90b7ab34857d5da42fe6b5210f36a90b7a2d4843d5aa42de6d5216f46690af99860000003f78fdfbf76fdc88bcd111898847cccccc34626221f000068e0006c2000b046223e8aed110f4142451e98878987445bc37636120f1208087a014c5fd03202de20b11f01278987445bc44c3a22de64bc0c021e61d116f11a88879914457c4da22fe088788d4443c200000003fd7fedfdf7be243e805317f41a8887a114457d01a42be235110f11298b78000253638104a6c7223017f = true := by decide +kernel
  have h13 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 39 41 0x1b94c53d10c9a629e8655313f55a9087a2ad4843d0daa42dead5216f0c00014fad81f5b53eb01812793b485fc9da42fe4ed217f36a90b7860000ddffaafdbbff7fcc89bd59a42be180007abfda57faeaff73024f36a90b79bb485fcdaa42de100007df5babeb6f7d6f3024f0c000397ffd7ff27ffff98137860001d9bde353b37bee8c09bc3000077fff1fffcfffee6447e6668b5210f56a90b7869c2c447e8b5210f3345a9087999a2d4843ccccc0000069010a1a000041888f9ba4453d5c2427e651114f4435498b7a8f4c43c215f31e9887ab5485bc9da42fead510000ecfe59ffd9fcbe0604dead5216f26690af93b485fc9da42fe4ed217f08000369ffe53ff5a7ff981279b5485bc9da42fe80930000f9f7f1adf1efef5604de6b5210f36a90b7abb485fcdaa42dead5216f0800037deee7bdd5f7bb9812786e02c447ead5216f56a90b799a05484fd16a421e6815213f30c0000007ee5fbf7eedf991179999999800001928004500042c3111f = true := by decide +kernel
  have h14 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 41 43 0x221b94c53c56a421e865d114f32e88a79b5485bd47a621ea3d310f36690afaad4843c4d1208c0002fefd355bb7f7e81813f9b5485bcdda42fe6ed217f56a90b79b34857cdaa42de4ed217f0c0003fffb77bff7f6fe181379b5485bcc5e1d8c00017bff66b2f7ffdc181379bb485fd5aa42dead5216f36690af999b5485bccd9a42be64a5214f3345a9087999998000090880824a800503111f37298a7a221bc4453c30000fdefcdffdd980006241e8a3d310f436a90b79bc4853d04a62be6f1214f56a90b78a2711180007b3fb4bbf67feb03126f434980007bffe4bfc6dfff43027f36690af8400003468d1a3428d1a0c08bcdaa42de6cd215f27690bfab5485bc30000f5ebc5af5cbd7ac6045e100007fe3f6f1fef8ffe3023f37690bf860001b9f7dbfe73efff8c89bcd9a42beab5210f36690afab5485bcc300000cfbedffb9d7ffc644de80d214f36a90b799a034853c81a429e666610a780004010200282a30903111f = true := by decide +kernel
  have h15 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 43 45 0x110f262dea65114f52a989f842be8ad5216f27690bf860001b9f4fbff73eff80c89bd5aa42de4ed217f27690bf860001ffeeeb7ffbffdc0c887c9da42fead5216f0c0003d7ad56bd72f5e818117860001f7befaf7fbdefc0c093d59a42beaed217f0c0003fbf9e7fef7f3d819137ab5485bc30000feed7defeddbfe0644deaed217f56a90b78600003dfefaf3fb7ffc0c89bcd5aa42de6ad5216f3330c0000000c925e6518301893799a2d4843d13a427e0000c7180a511100100c447d115ca629e8661114f44085bd156a421ea3d310f427690bfab34857c30000bc76358eccf1d806049e4ed217f27690bf9b5485bd56a421e4cd215f27690bf923013108f93b485fd06202de6ed217f56690afab5485bd5aa42de6ed217f56690afab5485bcccd56a421e61a70b111f99999980000005000798028003111f = true := by decide +kernel
  have h16 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 45 47 0x57298a7ab5485bd11111156a421e180007e6af25f9afcc003221f27690bfa094c57c3000013701984dc26e006443e825315f41298af8600017fb9ebf739fee00c093c9da42feacd215f27690bfa094c57d04a62be44c884027ead5216f41298afab5485bd59a42beaed217f41298afab5485bcd5aa42dead5216f344e909f860000003810cd7829100c883c49a629e18af8000400c20018a238403111f4452698a7aa7484fd15da42fe10878a44c5bd159a42be2653000053ea687d6d4fac06049e1087ab34857c99a42be108789a44100bf93b485fc210f14480bf93b485fc210f57690bf8421e1087abb485fc210f0843c210f57690bf8421ead5216f56a90b7ab34857cc30000001e0866bc148c06441e610879800021520440040d4803111f = true := by decide +kernel
  have h17 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 47 50 0x8ae5314f54e909fa2bb485fc215f16690af91f4c5fd47a621ea3d310f26690afaad4843c36c52023f55a9087a8f4c43c87a027eab5210f55a9087aad4843d156a421eab5210f55a9087a8f4c43d56a421ead5216f55290a7a8f4c43c00004008410801040019000021520440040d4003121f57298a78a84c5bd054262de2b5310f51e9887aad4843c30000fcd7e4bf35f98006443e4ed217f51e9887860001ffeafb9ffbf5c00c09bd47a621e28d316f55a9087a0b405fc9da42fe008f860001fee7fbdefbfbc00c093c51a423e28d211f21e9887aad4843d47a621e28d211f52698a7aad4843cc3000000160866bc148006441e88d211f000009012024008080064000100208006288e000c487d5ca62beae5315f44413c8087a9c4457c47a621e261110f123080af8a44c5fc44a62de261110f121298b7820001fbb7fb77fbeee00c097d44a62de2180007edddafb7e6fe803021f10c00037eedf2f7a5df801811f860001f7f7bbfdfbefe00c08bc484a62dea25316f122488b788f4c43c49a62be261110f11488bf8994c4bc52262fe255314f005bc0001200000024000001900000054408000a88003027f = true := by decide +kernel
  have h18 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 50 54 0x2b94c53c58a62de281316f4455a9087a2ad4843c30000eedbbd7efdf80006445e10b7a8f4c43c316f080003fbf7d6ffb7f0001813f8400007cf9f3e7cb98000c08bc216f005bc216f51e9887862de22a0001f5fffbeefbf0000cc43d156a421eacd215f30c00001afd657eb630001911f842de10b780000841082104000003200008020400505440006243e810bfab94c53c56a62fe88acd215f47690bfab5485bc51a423eacd215f51e98879174053d5aa42de4cd215f55a9087ab94043d47a621e00b7aad4843d59a42be180007e2bf25f8afc0003221f51e98879aad4843d53a427eab5210f300000002004208000006400002022a802a8a0000c487d1056a421e4ed217f085bd47a621e8ad5216f0857d56a421e10af842be10af842bea45013f0857d0215f0857cccd56a421e00002d0120a01280000c800000029003cc014001890fa2b5485bc215f40d8238887d56a421e100007faffaf7fefd4003027f27690bf86e13c447eaed217f451e9887860001fd9bfbdfdbb7000c89bd56a421e6a3d310f30c43ccc0000500b414805040019000031c6029444400003121f = true := by decide +kernel
  have h19 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 54 59 0x14aa627eae5314f57298a7a9b404fc9e2029e008788b14718b79394c53d5ca629ead5216f0c00037d7e77afc6000018127800024b216d25240000320000901b400111000006243e8a55313f52698a7a934c53d49a629ea4d314f16690af8a74c5bd5da02fe44d314f005bc89a629ea4d314f423a66317f47690bf8a74c5bd5ba627ea4d314f30000002809818000000640000d08868d06000000c487d49a629e18000537f34de9eb00003227f538809f9174053c9e2029e1b425011f8a94c5bd53a427e180001b3b3cffbe300003226f3000066648d98b1200006400010134804e0800000c487d5ca629eae5314f52a989f842be82b5210f5228087abc4043d4aa627e455313f452a989f98ad4843c0000620bc1d83700001900000192820450000003121f56e989f842fe2a1316f0c000142850214204000181178ad4843c51a62de2a1316f23280a7a944043c51a62dea51013f560808fa92800076bffef7fedc0003014f14698b78a44c5fc3608e221f352698a7a954c4fc0000a104821452800019000000d2061434000003121f = true := by decide +kernel
  have h20 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,22),(2,38)] 0 59 77 0x57298a7aa0404fc9ca629e00bfa9a404fc010f27298a7ab94c53d5ca629e0000328661ce3800000c800018a9030220000001890fa0ad4c5bd53a427e10b7842be8a75013f0043d4ca027e4e5314f085fc217f085fd5ca629eae5314f15698bfa042fe10bf8ad4843c0000102304408400001900001152060440000003121f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,22),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.app (Cheap.HC.of h9) (Cheap.HC.of h10))))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h11) (Cheap.HC.of h12)) (Cheap.HC.app (Cheap.HC.of h13) (Cheap.HC.app (Cheap.HC.of h14) (Cheap.HC.of h15)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h16) (Cheap.HC.of h17)) (Cheap.HC.app (Cheap.HC.of h18) (Cheap.HC.app (Cheap.HC.of h19) (Cheap.HC.of h20)))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,22),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed22 : checkOwnerSeed 39 22 = true :=
  Free.cover_seed r39 (by decide) top22

set_option maxHeartbeats 0 in
abbrev top23 : Free.Cover 39 (Cert.seedSt 39 23) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,23),(2,38)] 0 0 19 0x10d572421e6ad9216f56c90b7a36485bcccc00001ffbe77fcd3dfbb888fa2b6485bd5b242de4d1215f0800001bff767be7befcf8137ab6485bc2000007f7fcfefbcfdffe049ea8b804421e1ae011107aa280d109f9999800003ef7e2b68f73fd7111f333333000003fefddffbf73dee223e88a1213f346890afa344857c35c02220f35490a799804843c000006fbf77def6dfd3888f86000000fcfb7ff5f9f80c89bc200000040810200081026045e4d1215f46890af9998000007f7ceffdde9ff7111f33080000004fe709ede13fb81279844853cd0f06884fc000001fbf77feff9feb888f99a1a405fc200000036eddbb36e5dbe045e100000001c2870c1c3873022f40090878000001f7eeff1fdbff7111f550909f9840000003dfb1fb7e377fc093d11406884fcc0000005bf77feffcffb888f9840000000952a542952a5c08bc200000006fdeadbfd5bfe049e891211f0000000efddffbff5fee223e6688a034427e211214f00000006fddffbff6fee223e661000000004e722539139f023f300000002fddffbff77ee223e6642b48c02de6801210f00000000fddffbfd7bee223e66201210f20890a7800000007eeffdffbeb7111f44501a213f0800000001468d0a3468d811799800000003ee7fdffbf77111f340090878400000000030e143870ec08bcc00000000f77fe7fdfdb888f840000000002040010204c08bd002421e6819213f0000000019dffbff7fae223e801210f4009087a09d2100bf9044853cd032427e000000001baff6faff9c447ccd10c8447cc48202de10878000000000effdffbff3111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,23),(2,38)] 0 19 25 0x310f57a98878ae4843d5b242de18000fff77ebff9ffee03221f26890afa344857d5b242dead1215f57890bfab6485bc35c02220f56c90b78400000077f8ffe7f8ffdc483ccc0002defbf46e4dddfeb888fa2042deab9210f0d8a48887d572421ead9216f55c908793c485fd517008843d5b242de100007e553e2a9c954fcb023f080002c58b162c40b162d81178600007bb7fbbff26fff7c89bcccccccc00039679b31f65f95cb888fab94c53d15ba627e8a3d310f0843d5a242beab9210f26890afab6485bccd52429e6000087e9ebbff57efedc447d147a621eab9210f455c9087ab6485bcc22429e4d1215f56c90b7ab44857c200003ffdfddffb7bfbbe04de100001a3468d1a1068d1b022f333330000367650cffb7f71ee223e8ab9210f0c00007fbbf5ffeeff701910f8400003fdffbacf73fff5c09bd5b242de8d1215f080000024232118084847890f999980000bfd7eeffcdcafe7111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,23),(2,38)] 0 25 28 0x18878ae4843d15b242de285317f455c9087aae4843c35c02220f27890bf86b804441ead9216f56c90b786b804441e100000fff56cf1dbeaf9f126f56890af84000001b9f8f7379ae7fc493ccccc42229e0001e99d7b8e627afe5c447d572421e4f1217f56c90b7ab6485bd5b242dead9216f356c90b7ab6485bd5b242de666660003eff9e2bf33be7bcc447d5b242de4260001dffffbfb9780000cc5bc572421e81b149110f93c485fd15b242de4f1217f55c908793c485fc9e242fead9216f26890afab44857d5a242be10000001ceefe75ff3bff123f3330890a798000e1d268cfb5fbb6f3111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,23),(2,38)] 0 28 32 0x8af5310f52a989fa0421eab9210f27890bf93c485fc10001ef7dfcdbdafbfdbe04dead1215f56c90b7999999aa8484fc402421e611214f0001b3f4e9db7baf096e223e2b9210f456c90b7a213c485fcc4a62be18000ba776ef674efde03226f080007fe7ff777ecfffef813784000068d1a342851a346c08bd5e242fe6d1215f333333330001c374fdcdebdb516e223e2b9210f44148908f860003ffdbfafdf7ffb00c887c9e242fe4f1217f27890bf9344857d5b242dead1215f56890afab6485bc200008a5c50e29114b8a6243e610000001ea8f54daa3d53121f330000f6ec3d1eb1fd7fae223eaf1217f15698bfabd4c43d15b242de8ab9210f55c90878421e18000777f3abf9ddfee03223f27890bfab6485bc200002040810200081026045e18000faedeee7b5dbdfcf226f56c90b7abc485fd5b242de66ad9216f36890af9999998000d9a054eb3954afd3111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,23),(2,38)] 0 32 36 0x6d1215f4435c90879ae4843c9e242fe4f1217f27890bf9b44857cda242be1ae011107ab6485bd11406884fccccd032427e60001edec913f77fe53cc447d5aa229ead9216f55c90879ae4843c9e242fe6d9216f36c90b799a2280d109f999844853c0007dbfaf736edf47fb888fa934c53cd0da2229e18000d3be9ef4fda70003121f0da0e8493c20001a7fd3de9fb4ffa06243e6d9216f36c90b7ab44857c30000003cf5effbf96ffe44de6666201210f30890a798000f23f5e67fdefb487111f56e989f842feaf5310f55c90879b44857c50a62de6ab9210f27890bfab6485bd5e242fe6d1215f56c90b784000020e103082041c20c487d5e242fead9216f335a90000007f7edab4feffb7126f3333400908780003a6f5ee388ba97d7111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,23),(2,38)] 0 36 41 0x32a88a7a1934c53d0db242de818000fee9faeffddbf003226f56890af9b9484fc9e242fe4b9210f36c90b7a344857d032427e8b9210f3335490a798000c39a78afbdefbca3111f37488a79a54c5bcdb242de180006ebf1cdedd7f3e03226f27890bf860000002140900042812c80007febd665fed7afc981b793c485fcde242fead9216f56890af999998000dbef5ce7fc9f8fe3111f37088a7862deab9210f56c90b7ab6485bcda242be6ad9216f56c90b7860003fbb7f9bfb76fff7c89bc20001fdf57cbeabf7d5fe049e1800002124a320024956720000d9db2899b3b6553626de661800000ffde7eddfdbfff226f330d7008883ccd002421e0002ed7df92b86e0ff1c447cdea621e81b951111f84000377956af2a5de500c093c9e242fe4f1217f26890af93c485fc20001fc7efd0fdbf1fbfe049e6d9216f36c90b799a2280d109f998000f3fb780fd5afbbf7111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,23),(2,38)] 0 41 46 0x8af5310f53488a786c524443eab9210f40843d5b242de4f5214f26890afab6485bd572421ea8e45c021e13221011f9bc485fd5b242de66660003a4e8a199f77ee00c447d4ca229eaf5310f441298af860003ffdcfafff7ffb80c887c9e242fe8a5017f36c90b7ab6485bcda242be68d1215f55c9087998000dbdd3ecbfcd8af03111f30c0007f5f8f6ffebfbf019137ab6485bd5b242deab9210f37890bf99999986a034447e60003effd7bbf86d2d40c447d115ea229e6a65311f40c0007d7fb738faffef01913793d4853c9e242fe6d9216f25c908786000373efb9a6e7dffb0c89bc20001fedfddf7fbf6ff8604fe6d9216f55c90878600019fffb97b37fffa0c09bd572421e411214f33330001279e1c54d1dc7f86223e8af5310f325c908799999998000f9ff76effddf8663111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,23),(2,38)] 0 46 51 0x2b6485bc30001efdef5ff7bc00006447e2b9210f1110001df9ffddffaff000662fe4f1217f56c90b7aae4843c9ea429e4e5013f56c90b7ab94043d04440000007fd5ffeefc001909f8000020402004000000320001c384d19f7bf70006243e1887abd4c43c572421ead9216f148908f8023e291211f56c90b7aae4843d0522423eab9210f455c908780005bd77e8dcdbba003111f253e88a7912bd4c43d4ca221e18000f5ead6af5cbd7003123f14a98bf8891b4c5fc4dea02de2abd015f52688b78890f4c43d47a621e4b5317f11e98878000c0c0e6018181c003200002054108040a8200604fe671114f4085bd572421e1b149110fa094c57c9e242feab9210f27890bfa094c57d5b242de18000ffcddef9b9ff3003024f55c90878600018b162858b162c00c88bd552429e6660003cb34d98fb2fca00c447c210f0843d14da229e81087ab44857c210f0843c210f26890af8421e610879998000c1fa7a8f7d5eb803111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,23),(2,38)] 0 51 58 0x15ba627e18a7abd4c43c572421ea4d314f15c908798ae4843d5ea621e2a1213f15c90878a8484fd49a629e1b149110fa934c53d00001937af73c4500001888fa954c4fc210f23480a7a924043c9aa029eae5314f000040080400800000064000367e9d3bef740000c487c572421e855313f57a988791a4053d5ca021eab9210f56890af8000084100090000000320001c374fdcdebd00006243e10b793d4c43d5ea621e10b79184053d5da021e10b79bd4c43c216f55c90878000048080100000000320000f4ec3d1fb1f80006243eaf5310f15c9087a2b44857c30001fefe7dffcbfc0006049e4f1217f574808786cc8c047eab9210f55c9087ab6485bd572421e618878000000000040080000320001b6eaed92ca780006243e18878ae4843c215f15698b7a2ae4843d572421eab9210f56c90b78600005cffeafff67c000c88fc215f150909f80000100200c0100000320000f44ebdc7713c0006243eab9210f27890bfab6485bc9ca027eab9210f356c90b7a8f4c43c000000001000080000190000fbde78afdcef8003121f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,23),(2,38)] 0 58 77 0x310f53e809f802feaf1010f0c43c572421e0000100211402000000c800039fdbc07ea000001890f8b44857c217f085fc9d2029e0087842fe0000120260400000000c80001dbd9237ee800001890f86000367def8fbd600000c093d5b242dea71013f157280879344053d572421eae5314f0001b6febdcdbb000006223ead9216f57a98879394c53c572421e4e5314f57a98878b6485bc00002504a080000000190000ab1b2a6ebdc00003121f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,23),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.app (Cheap.HC.of h9) (Cheap.HC.of h10))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,23),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed23 : checkOwnerSeed 39 23 = true :=
  Free.cover_seed r39 (by decide) top23

set_option maxHeartbeats 0 in
abbrev top24 : Free.Cover 39 (Cert.seedSt 39 24) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,24),(2,38)] 0 0 19 0x154a427eadd216f355e9087ab7485bccccc00001f72f6ffdf73ff7888f8421ea4d314f0800001b8ed476c3b71db810fab7485bd5ba42deadd216f46a90af999800003fcfed7fbc37feb111f55e9087aaf4843c2000003ffbdbbf7f77f7604dea2d8bc4000003dffb7fe7affefc09bcd12a423e88a43c427e6000007fbbb7fefad7bbc447ccd1aa42be86ac2c429e686bc0c421e615214f000001fdfd9ff7e8ffde223e18000006efe7ffbfedc03221f0800000214205081428518117998000007efedffbfe7fef111f345e908789a90f109fa2290f109f84000000feebf7e7fddfec09bcc000001f2f6efdffbff7888f998400000018b28c4b462dac08fc30000003f7dfb77fe7ff644de10000000006dbf2dfb6ef121f0000003dfdbff5fe7fde223e825315f44a908f9840000003e78f9e3e74f9c08bd45589804fd095858853c92a423e60000003bfa7babfd7fbc447d14a427e8ad214f080000001fb6ebd7dd7ef8127840000001fb3e7e6fcbedc093c902400000017dbeaebfd1f7c093cc0a421e60000001afb77effdbf3c447cd03a427e1af03110799980000002f69ffbff77ef111f33502908799814843cc00000007f6efdffbdb7888fa29484fcd14a427e600000003fb7feffdf3bc447cc200000000d9b6d5b6edb6043e600000001fb7feffdfbbc447c2000000007daff5fffe5e04de6600000000fb7feffdfdbc447cc82a429e405210f1029087800000001edff3ff7faf111f333000000001dbff7feff9e223e805210f34636111f30843c20000000005f9e5ffffe604de415214f330000000005bdf5deffce223e815214f340e909f8000000000dffbff7feb111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,24),(2,38)] 0 19 26 0x8add313f0c000d0fbfe3fa9f000019137abd4c43d5aa42be10afaaf4843c57a421eabd210f56e90b7860007bf9f5bcfcfe7f60c88fc9ea42fe1800099773e9d32ee7f7b226f56e90b7abd485fd5ba42deadd216f33330a90a7998000b13656d973f77d63111f4317a98878ab4853d1155a429e4f5217f27a90bfab7485bd5ba42deadd216f3333330290878000e3aad6dbb9ee7d6f111f4451e9887a8f4c43d5ba42de1ab0b1127aaf4843cd5ba42deadd216f54521e213f3330a90a7800057eaf2dff26f6fef111f52698a7a8f4c43d0d5ba42de6add216f080001ff2df7e59bfcb7f8127ab7485bc35e06220f56a90af89ab0b10a78400000006993a64e9c3ac48bccd42229e0000df6bbb7a25fdebbc447d157a421eadd216f26a90afab54857c200000003040c103060c6245e66610000000004f7ebbf7deb121f00002ffdf99ff77edb9e223e88aad214f41298afa354857c300001afefd3ff5bdfefe44deadd216f56a90af999800005debedffb1f3fef111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,24),(2,38)] 0 26 30 0x57a421e18878a9484fd157a421e8810afaaf4843cc9ea42feabd210f56e90b7ab7485bc9ea42fe4d5215f30c000007bff7fb9f6ffff913798400000007fad4efda9ffc493cccc2a429e00018178733defd5be3c447d5ea621ea4d314f40dd29888fd10daa42beadd216f08000bf7e776fccfdf9df81279999998001e56afe9fbbbb7e6f111f0d9258887d03000078c1c41e30f18006243e4f5217f04000ff57df6ae9fd5f7f812793d485fd5ba42deadd216f3333330a90a7998001f7debed3d9cf76e3111f56e989fab7485bd57a421e8abd210f56e90b78600059facb967ab3f590c887c20003fde77dbcc7f79dfe049e4f5217f080003264c913244c99338117ab7485bd5ba42dead5215f56e90b786ddac40000d4ffd9eda9ffbbdc4dbcc2000000c110608010441e247e6d5215f333340e909f8001b79eaed640cd77a7111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,24),(2,38)] 0 30 34 0x1b74c4fc37cae224f57a9887ab54857d57a421e1800161aa0c506ac35403221f56e90b79b54857cdaa42be10001beaff6d5fafabfdf024f3331029087998001b17ef6c5fbfb3f6b111f427a90bf9894c57c9ea42fe4f5217f08000ff57df68f9fd5f7f8127ab7485bd5aa42beadd216f346a90af9999a014843cc000fbfd766de93cb577888fa8b45b1097abd4c43d57a421e18bfaaf4843c9ea42fe4f5217f27a90bf820007fffff937effffa7c09bc9ea42fe4d5215f46a90afab7485bd5aa42be10001841c20e103083843121f56e90b7ab54857cd5ba42de61000000057ef5f38a7feb126f3114a6e2000000005cfb93eebdf624de6600075b78f30303b5bbac447d5ea621eaf5310f15624e314f56e90b7a954c4fc9ea42feabd210f56e90b7860003bfe073f80eff800c093c3000373eefdfce7dffc0644de18001fdfcb6fefbf9ef03226f56e90b793d485fc9ea42fe08001ffffbecefbff7f9f026f56e90b799998000e136169cfbfb77ef111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,24),(2,38)] 0 34 39 0xc000fbd9ff3bfdb00001893793d485fd10d7a421e6d5215f36e90b79b54857cdba42de6dd216f0d7818883cc30000007f7cfb77fefff644de6682d211f0003ef95fca7d0feedde223e88abd210f55e9087a094c57c30003fbb7dd3ff76fff0644de6dd216f36e90b79bd48000bfffbf4f7dff7fdf81379bd485fc35e06220f36e90b7840001b4fab29f42d3eadc493d5aa42be66d5215f3345e06210f3330003ef1ddd2d84b8fd5e223e6d9114f40c000feadff6ffddb00019137a060007ffbbf97fefff700c887c20000c183040c10306006245e4f5217f36a90af840005bf3fb367e6fcfedc093d5ba42de6d5215f30d7818883ccccc2a429e60007d9da5b76ef79e53c447d5ba42dea4d314f4085bcd5aa42be4f5217f36e90b79bd485fd5ba42de666dd216f33080000005f154b9e3a9778907998001d1fefcc7caaf1eef111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,24),(2,38)] 0 39 43 0xa4d314f40843c30002ba6dd54db2e9b006049e4f5217f080001db8e5476c3b71c1810f9b7485bcdea42fe6dd216f356e90b7ab7485bd1aa42be660007cff2bb5f4b25ff0c447cc9a629e86e9213f55e908793d485fd57a421e6dd216f25e90879b7485bcdba42de6dd216f36e90b7aaf4843cdba42de6f5217f56e90b79a8b62f1800004eff6fef9cfffe3226f40e909f9a254847cd03a427e0007d77a931509ad5b8c447cdaa42be6dd216f36e90b7a1994c5bd5ea621e6dd216f55e9087a094c57cdba42de6dd216f27a90bf93d485fc97a421eabd210f345e908799998001426ed0cffbf67d43111f432888a7aaf4843d57a421eabd210f436e90b7a1b7485bc9ea42feabd210f0dd07888fc116f6a90af93d485fc9ea42fe4d5215f36e90b793d485fcdba42de6dd216f36e90b7999b7485bcdaa42be618000002ffc7ffbff5ffb221f402908798001c3c0d012aa657fe3111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,24),(2,38)] 0 43 48 0x15ea621e81087ab54857d5aa42be825315f41298af8421e1087a094c57c84a62be1087ab7485bc210f0843c210f3330003af91e5b4e2dad006223e8abd210f55e9087a994c47d09ea42feadd216f355e9087860007ffbbf9fbefff700c887c84a62beadd216f41298af9bd485fd57a421eabd210f3452909f9a29484fc000bb6d376b40b7b401888f99a4453cdaa42be669114f57a9887a22af4843c9ea42feabd210f27a90bf9b7485bc97a421e4bd210f37a90bf986a43c447e66600018dc9733defdd300c447ccca229e8af5310f57a9887a2094c57c300013d4325a864f50c06449e6dd216f55e9087999a2b4853cc000ba3f5f66fdba9f81888f842fe8abd210f37c88a79be4853cd57a421e6dd216f336e90b7999800163ee5e5bfafe7f83111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,24),(2,38)] 0 48 53 0x1b24b110f86000774fbeabf6dd4000c093c9ea42feae9010f27a90bfab7485bd5ba42deadd216f30000004000000020000640007de7afb4f673c000c487d5ba627eadd216f55e9087aaf4843d5ba42dea65311f574808793d485fcd7a421eadd216f532988f860001f57dfaffebfa000c89bcd57a421e60000000000022040000c8000dbcf576b28668001890f99f4453c3000007c0bc05f0000006243eaf5310f14a908f842beabd210f15e9087aaf4843d57a421e1000162c58a1628588003022f27a90bf86d094047eadd216f55e9087ab7485bcc000800000004000000190000b12656d97bf74003121f0c0000af87743bc100001890f8600076fdbfbfecff7800c09bc9ea42feabd210f55e9087913425009f86e94c447ead5215f56e90b7aaf4843c374a6223f0c0004ca0f51940eb30019107ab74c4fccc55a429e000440d008026028000c800073e1166820a8b001890fabd4c43cd57a421ead5215f316e56313f27a90bfab7485bcccc000000810022000000190001e3aad6dbbbee7003121f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,24),(2,38)] 0 53 60 0x217f30d9258887c8da029eaf1010f27298a7abd4c43d5ca629e2bd210f300000040208000000006400055f5bb87aac00000c487d5ca629e2a9316f57a9887ab94c53c9aa029eae5314f000010021040000000064000685fbdb37ef00000c487c9ea42fe2bd210f52698a7a934c53d10000000088100000000190001f7faecdfd2600003121f0d9258887d5ea621eabd210f55e9087a974043c8ca029eadd216f26c80a7aaf4843d1aa42beaf5310f37a988786c92c443e281316f356e90b78000000080120200000320003a5bc798181c00006243e10b7abd4c43c374a6223f085bc9ea42feabd210f085bc30001fbf53dfea7f00006049e10001fded7efdabf80003024f52a989f842de2a9017f085bd494000fa7fff6ffdec000180a7842de000384d85a77efe0000c447c9ea42fe10afaaf4843c57a421e4f5217f55e9087aaf4843d00000500a0140040000190000f45e3ec57b740003121f56e90b7842be10af840007f9f7fb7eefe8000c093ccc000080a00200000000190001e56afe9ffbba0003121f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,24),(2,38)] 0 60 77 0x56e989f9394c53c8da029eae9010f0000002800182000000640003df2bfb4fa000000c487c217f15680bf802de4ed010f0c43d057a421e2bd210f0000108200420000000640005de3bba5b0800000c487c314f0c000deadff6ffd8000019137a29d404fd5ba627e4d9014f0800097e7f67cfc8000018127abd4c43c000008030000000000190001b67696ddbb000003121f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,24),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.app (Cheap.HC.of h9) (Cheap.HC.of h10))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,24),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed24 : checkOwnerSeed 39 24 = true :=
  Free.cover_seed r39 (by decide) top24

set_option maxHeartbeats 0 in
abbrev top25 : Free.Cover 39 (Cert.seedSt 39 25) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,25),(2,38)] 0 0 20 0xac1210f57090b7ab64857d5c242de66668a9213f418908f9804453cc00007feff5f7baf296d888fa094c57d5c242deae1216f56c90afa93319108f84000000850a140810a14c08bcc00003feff1bfb777fef888f98600000767baf7cecf7fec89bc2000007df9cfbe3cf7e7e049ea8c014421ea8c014421e1aa11111f9998c4847c00001feff5ed1fb7feb888fab04843d5b242be1000001ffbcbbd7fb7b77026f445422213f3318908f800001fdfcbff7fadfdf111f430c000007ff673fbfefde19137986a844447e809210f000001f3dd7feff9ffbe223e6821213f345890a798000007deebff7fefedf111f55890a78400000033c9e659bccf0c093cccc000001efb5ffbff3fef888f998400000072fbfd5fe4fffc09bcc211f0000003bfd7feff57fbe223e6819214f3080000007f55fbbc66faf813fa064853c0000006df5ffbff6fef888fa2c4853cd518028843cd062423e809210f0000000bfd7faffdcfbe223e6831211f418908f980000001febff7fef7df111f3454909fa0c4847cc0000000ff5ff9ff7def888f9a024843d012421e809210f136880000000be7ed1fbf5ef022f3c80b78400000003417380b9d05c08fccc00000006f57d97f7eef888f9a0c4847c2000000000c182060c186045e00000001faffdffbfb7c447cd062423e600000000faffdffbfd7c447cccd042427e000000007affdffbfe6c447d032429e809210f3000000001d7feff5ffbe223e610878421e831211f0843c210f000000000d7f8fedff9e223e231211f418908f9980000000029ff7feffd7111f08000000000122048912181178864853c462423e419214f412809f9064853c81a029e287d016f08000000000020008102189178000000000a7a2faffdb111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,25),(2,38)] 0 20 27 0xaf5310f566908f8b8485bd109f242fe4f9217f0c001c66ef84dd319b80181279364857c20005fa6fd17e8bf4dfa6043e10003f6d7fedae7db5ffb024f57090b7ab8485bd5b242be66666666000e1ba7ea6f1eda8b7c447c3000357fefdf6e780000644de86c45110f6c90af93e485fcccccccccc000f3fefd5ff9bf0ced888fa8880006ffef6fff5c00003310f5609087ab04843c9b242beae1216f30d508888fccc32429e0003bff5fafdd7e9ff7c447d115c242deac1210f441298afab04843c3600a220f54600a210f57090b7ab8485bd5c242dead9215f0d508888fccd042427e0001a675fabb89ebfd7c447d5ba627e88ae1216f5609087ab8485bd032429eac1210f57090b7ab64857c200003de1ed0f687bc3de043e180003f7efcdbf76fdfbf222f33333000059d9493feefdc7be223e82b1214f51300003efbfdfdef7bf006621eae1216f080000cfd7f1fabd3f5ff812799980000f7d7ebff7beefdf111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,25),(2,38)] 0 27 31 0x2b94c53cc5eab8c5bd5ea621eaf5310f41609087ab04843d04a62be10002ffee9e6cf7dd3e03026f27c90bf9364857c20000edc76c3961db8ede043eaf9217f333333330005d8d95975ef7ddd86223e8ae1216f41298afab8485bd582421e6ae1216f57090b799999a08484fc001f7fcf35fb9df3de5888f8b34847c54262de8ac1210f0c001e5faf27dd97efc01911f93e485fc200077bfffd7e67fffefe04deae1216f57090b7ab64857cd5b242be1000000bf74fba7d97eeb121f333330006deebfc5f66c57e3e223e2c1210f1609087abd4c43cdc262deae1216f27c90bf9364857cd5c242deae1216f08001a51d2869434a3a51890f9b94c001b9d3ff5f63a7ffbf91379984b844249e6610000006f7edfd6febfbf120f33418908f8002ed7dfa2b86e0ff1f111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,25),(2,38)] 0 31 34 0x206000f8df7db9bcf00000c483d0211f556632211f5609087a094c57c9f242feae1216f26c90af9b64857d5c242dea4cc64423e6100000021428502142853022f330003dbb0fc6ec7f5febe223e8af5310f085bd582421eacd211f560908793e485fd582421e4f9217f54600a210f57090b786000dfffbf8abdff7f97c09bc3600a220f08000bffdff6df97ff801810f99998001fdffeefb53fbffdf111f3690001f7efdebb52fdfbf7022f0d2178087c0000018000100006001980012801240020a0049720001af95b5f2a6be56d6069e180005fffeefbf6fffbff223f333333300079679b91765f95cbe223e888af5310f4105bd9a423e88180013d4126a864f50803224f27c90bf93e485fc9b242beae1216f56c90afab64857c3000000fff9cbeffdf79e44de668b1214f330490879980030e69e2bcf7bef28b111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,25),(2,38)] 0 34 39 0x366988f842fe6e1114f437c90bf9b34c47cd582421e6e1216f27c90bf93e485fcdf242fead9215f57090b784000536a9b14d8a6d536c087cdf242feae1216f30c00000fffe33fbfdfde791379999a024843c00074debd0f11752faf888f9b94c53d11582421eacd211f44441298afab04843c9f242fe4f9217f57090b7ab64857d5b242be88a8446000001ffb8ffdefbef7c88fccd032429e6000e1d2698fbdfbb6f3c447d0dc242de825315f36c90afab04843c9b242be4f9217f0d8028883cdc242de6e1216f37090b799999a0c4847cc001f7de6f46d8df77a3888fabd4c43cc52262de222000ffff5fb9f5fffe00cc5fc9f242fe4f9217f36c90af93e485fc200076affed5fedabffb6049e6e1216f57090b799aa3319108f998003cfede42f56beefdf111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,25),(2,38)] 0 39 44 0x40c43c582421e6e1216f08001008820110002200189279364857cdc242deac1210f36c90af9b8485bd582421eae1216f5609087980016f7dde3736eeff03111f085fc310f084fccdda427e6cd211f0c000effe777fbbffdc01911f93e485fc9f242feac1210f0c0017cecf75ef9d9efe1913784000ffdefbbbddff7bf0c093d5c242deac1210f0c001fd3f633fda7ed7619137ab04843c37622223f33333300049e78d9534771fe06223e6f1114f4566908fab04843d04a62be4f9217f27c90bfab04843d582421eac1210f37090b7a22a11109f9999a08484fc000f6f64a5fbbff29e1888f9b94c53d0dc242de825315f27c90bf93e485fc200008102040800204086045e18002e9dfba9dd3bf7fb3226f37090b7ab8485bcccccccd062423e6000ebef54aded758f70c447c582421eae9114f16090879944453cc9a629eac1210f0843cdb242beac1210f37090b79b64857cdc242de6ae1216f33345890a79800307e9ec3df57aeedb111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,25),(2,38)] 0 44 49 0x6a1316f57090b78421e4a1316f27c90bf8421eae1216f33554909f98000000080000000400320007dbf2fd36edf46006243e671114f4085bd5c242de180013d0126a864f50003224f45609087a094c57c9f242feac1210f5609087ab8485bd582421e4220001fff7daefdbffe00cc5fd582421eaa9213f30003d33afd1dc4f5f006223e66d114f33688a7a2bd4c43d5ea621e6e1216f0843d51e8f8c00199406b3283d66401910793f4853d04a62be825315f5609087860007cf9b3a7cd9f3e00c08bc84a62be6d9215f41298af999998003a4e8a499f77ee003111f457a9887842deac1210f0c001cd7c392f8b35f001812793e485fd582421e18003c14c568291af0403020f56c90af99998003cb7d7c3ff5bcee03111f437e88a79b34847d11582421eac1210f27c90bf86000f7ffcd25edffbac0c09bcdb242beae1216f333333454909f9800367e996bef75e1203111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,25),(2,38)] 0 49 55 0x42beaed013f0857c215f4000020040081000000064000fbbe79afdcef0000c487c56a621eae1216f4566908f9334847c89a027eae1216f41e98879a334847d552427e0000000000001000000c8001b7baff17f9b10001890faa14453c582421eaf5310f56c90afab8485bc982421e4cd211f357090b7ab8485bd19a423e8a2cd3c623e66aa9213f3356090878002ed3dfa2b86e00003111f0c47c211f0847c9f242fe4f9217f0c001e76efc6fdb9dc00181278423e108fa0423e660000240000900000000c8001c364fd4debdb4001890fa9f4453c310f37a988786000f1a3ff9fe1400000c49bd5b242beac1210f0c001eff47d7f8bbfe001812788ae4718bf93b484fd5b242beaa5016f2609087ab64857d582421eac1210f335609087980020b414024008080032000080585c164ed80006243e18003eeb7f6dd67c00003120f30c001dfbb7c7dfbf7e0019117ab04843ccccc000040000000000400190003e7f5fabff77e0003121f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,25),(2,38)] 0 55 63 0x42feadd313f085fd51a027e6ae5013f27298a7842fe10bfab74c4fc59a423e2cd211f085fc000020040000000000190000e9bd7a9e20000003121f56e989fab04843c310f27e80a78621e22c1210f0000606c0180000000064000c1d2698fbd800000c487d5ea621ea81013f27298a7ab94c53d5ea621eae5314f000020450080040000064000ebe55daff8000000c487cc9ea621e471014f004fc9ca629eaf9010f5788087ab5404fc582421e80000000000000400000c8001e7f6f21fab400001890f8b04843d4aa627e4f9217f23480a78b04843c000001300604800000190001edd87e3f63c00003121f57a9887842deac1210f566908fa984043d5c242dea51010f57a9887ab8485bc30007eef7fddeefc00006049e2000177fbfedff2e00003021f216eaa011f50003eff7fdfee7800006629eab1214f000040000400800000064000f0cf3723ecb80000c487d15ea621e2cd211f57a9887842de10b7abd4c43c9ba029eac1210f554909f8000a1140000000000032000614d3c57def600006243e2c1210f52a989fabd4c43d5c242de1087a954c4fd5ea621e4cd211f52a989fabd4c43cc000064048100020000190003c0692c9bf7b00003121f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,25),(2,38)] 0 63 77 0xb34847c300035f77fddea000000604dea8d013f23880a78802de4dd014f26c80a780016fbd769ff0000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,25),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.app (Cheap.HC.of h9) (Cheap.HC.of h10))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,25),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed25 : checkOwnerSeed 39 25 = true :=
  Free.cover_seed r39 (by decide) top25

set_option maxHeartbeats 0 in
abbrev top26 : Free.Cover 39 (Cert.seedSt 39 26) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,26),(2,38)] 0 0 20 0x2b9485bd147a621eae5216f0c000037fd77ff6efafe1913786c41c441eae5216f080000044182204010609811f86c41c441eae5216f57290b799998421e600003cebb93fa353fe6c447d58a421e18b7999840000001ed0ff9a9fbb5c493d01a421e00001daff9ffbfb7befc447d5ba42beadd215f56e90af9374857d11589884fccc00001fddb3ff7f8ffdf888fab14843d035626223f3330e90a7800001dbee7feff9ffbf111f3335c9000000b4bc7dad6978fb026f30e90a7800000fbfe7feff9ffbf111f080000019e63cf7b34001813799a22b13109fa034843d01a421e000001cff9ffbff3eefc447cd113808847c20000007acca0d59841ee041e6825213f00000077fcfedffaff7e223e6610000000f3c178e8b8f47023f3300000037fc7fdffb7f7e223e6a8c41c421ea6ac4c427e25530000001ffdf7ceff3fee44de825213f00000017fcffdffb3f7e223e66100000004fedf8fdbe3fb024f08000000142050214205181178874853c2000000000dbfdf5d1b7e24de0000000ff9ffbfe7bafc447d15a427e6680d210f300000007dcffdffbcf7e223e100000001ac7a65af4ab7024f3300000003fcffdffbf77e223e60d210f25a90a7980000000fe7feffdfdbf111f33300000000fcffdffbfd7e223e81d214f340e90a7800000003e7feffdff3f111f34069087802fe1087800000001e7fefbdff9f111f30843c83a429e1800000000ef6effdff8f226f000000001cbfdffbff3e223e6660000000019ffbff7febc447d04a427e225213f080000000017ff37fff6b8127a834843c92a029e00bf9074853d04a427e825213f41a908f80000000026fe5e5ffa3111f41a908f9980000000007feffdffbb111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,26),(2,38)] 0 20 27 0x2c5210f0da278887d49a629e8ac5210f2150007eff6fdffcfbfe006629eac5210f27e90bf9374857c30000000a08800014170640007ffebe8ef9fd7d1dc0dbc20007ffdbf47fcfb7ecfe04deae5216f56e90af9999999800351fbd237e779c5bf111f456e989f9ab14843c50a62feae5216f57290b7ab74857d5ca42de8dd215f57290b7ab9485bd5ca42de1000000f976fbe2edf7e7120f406908799a09484fc0002ff5fe3521fef7d5888f8ad4853cc53a18c5fd5ca42de180007fffae7d21fffd7b027f54620e210f56e90af99999874853ccc0006ffdf73fe67e7ec5888fa2220f4c43d158a421eae5216f57290b7ab74857d5ba42be660d210f00003db6f4f3ddfbff7e223eadd313f556909fab74c4fd58a421eac5210f0c00013efff3ee79ffffd9137ab9485bc35626223f080001bfddb7fb32ff76d8127ab74857ccd03a429e625213f00002ff57c7dce7b7d7e223e8180001d3be8df4eba7003221f57290b79374857c91589884fd5ca42deae5216f0c000007efd7bf7cedfbf9117999800017fbf23fef3d9fbf111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,26),(2,38)] 0 27 31 0x2bd4c43c3000afdfbf5edd0000006445e2a9317f57a9887ab14843d158a421e825315f562908793f485fc9fa42fe4fd217f56e90af86001edfffc139bfff8e7c89bc9fa42feadd215f56e90afab74857cccccd03a429e0007676128f39df61efc447d0216f57290b78b14843c9fa42fe8891317f4562908784000807403801900e807c487c9fa42feae5216f37290b7ab9485bcdca42de66100001fbf6cbf6e9b7eff120f308000006ab755b2acd56f890f99998421e6001f4c8bf97112d1fa6c447d115ca42deae5216f427e90bfab9485bd5ba42be1b1071107ab74857d5ca42deae5216f3080000075fb2fd57eebf7890f98400000000597eabf75ebc487ccc003afd97e2753fa7fd5888fab94c53d0d58a421eadd215f356e90af9999998007cffb767f8ffcf797111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,26),(2,38)] 0 31 35 0x15ba627eae5216f456290879b14843d58a421e1000734f9a6cd2e69f343121f27e90bf93f485fc3000be767bcd7cecf7fee44deae5216f57e90bf8400068d1a302891a3468c08bd5fa42fe80d20005fdf739dbcbee73b624de6e5216f56e90af999a034843cccc0036fb5d425a27cb757888f9c04c5bd1ba42beac5210f5629087ab14843c3000fff77f9efdffee006443e4fd217f08002b5e9d63932d7a75b812793f485fcd5ca42de666666001a7eaff19fb317f6fc447d5ea621eac5210f40da278887d158a421eae5216f26e90af86c41c441eadd215f30c000007efd79f7eedfbf911799999998007c1fbf279eefca5b7111f436e90afab94c53d5ca42deaf5310f0c003ffddfe7ef7ffb801910fa094c57d5ba42be4dd215f080037f5dd73ef6bbaf7d8937ab74857d5ca42de666660d210f340e90a780049efabc79eb79deaf111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,26),(2,38)] 0 35 40 0x11158a421e88d06c423e84fd217f37290b799b74857cdba42beae5216f37290b79b9485bcccd11589884fcd01a421e80d210f000ebee5e8dc1bc9f776223e86e1114f4432a989fa0421e84fd217f080033d179e0bc745e7a3811f9b9485bccccccc00386e9ef1ef77ef2df888f9b74453d15ea621e18b787016c449e6e5216f435498bf93f485fc9fa42fe6e5216f36e90af9b9485bcc200004d866c33409b0cde243e6dd215f3080000035dc16b396d7738127840000000cd866833619bc487cd01a421e000e7e0f38beb5373efc447cdba42be180057efdfad7e8000003222f4457a988790c05b10a7abf485fd5ca42de8ac5210f27e90bf9b74857c9fa42fe1b10711079b74857cdba42beae5216f0d589888fc200000004081000408106045e6621d214f0c00000000e6ff7ffbfdd910f9800182fb625dedd99e9f111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,26),(2,38)] 0 40 45 0x58a421eaf5310f57290b7a2b14843d04a62be18007f6ffaeffedff5f03226f56290879b9485bd58a421e100006088304408220c03023f56290879bf485fd58a421eae5216f57290b799998006df3aae0f60f47f03111f4084fd58a421e829d211f36e90af93f485fcde2427e6dd215f5629087ab14843cdca42deac5210f5629087986000000176bdfbf7ebc0c88bcc001cf91ee3772fef741888f8b14843c58a421eae5216f27e90bf9b74857cdba42beac5210f562908793f485fd58a421e10007bbfce67f8eeff3c3024f4629087999980071fdb807feff9dd83111f4434e908f8421e810003870e143860e1c383022f36e90af9b9485bd5ca42deae5216f0d8838883ccd11589884fcccc003afd9fb3197f2f5d1888fa1954453d58a421e8ae5216f437290b792400f10a79374857c9fa42feadd215f57290b79ab74857c4f24000006dd69608daadacc49bc35626223f333340e90a7980078ed3727def51b513111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,26),(2,38)] 0 45 50 0x10878421e6ae5216f0843c3000fff67f9ffdffec006443e1087ab9485bd5ca42de10878421e10878421e610878001000000108810000320008bdc7f8940fcbc006243eae5216f1629087ab9485bcc00090080040040d800190006dfebee7fc6e47003121f33888a7a222b9485bd158a421e825315f27e90bfab9485bd04a62be825315f41298afab14843ccc002cf6ca43cf7befc01888f99b4453ccda229e66d114f57a98879b9485bcc9fa42feac5210f41298afab14843d58a421eae5216f333330007a5f5ec7bdbb36006223e8701214f37298a7ab14843d0e02229eaf5310f37290b7a06001abe6d5b3eaf9f400c88fd58a421e6dd215f08002eff73f3bf5dfee01810f9b9485bd58a421eae5216f5629087999800514d3723def7d9c03111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,26),(2,38)] 0 50 54 0x57298a78600167cb3f19fac00000c887d5ca42deae5216f562908793f485fd5ca42deac5210f5629087ab9485bcd4aa627e0000000000402000000c8003af997e2773fa0001890fab94c53cd5ba42be629d211f3000020010000000200064001f3eedd9febff0000c487c217f56e989f9a04453c58a6001f3d5efb7abc00000c483d5ca629eab00cc623eae5216f557a3e310f0c003ffc7fe7ff7ff8001910f8421e18002f3d178e8acf40003023f27e90bf93f485fc9e2427e00b786d8a4047eac5210f528066311f57290b7ab74857c51262feae5216f347a3e310f55a90a7a994c47d5ba42be271316f330c0000003d66507acc00191079980000480101002400003200088405181401400006243e67d114f0da278887d49a629eac5210f1214000fff97fdfddffc800662feac5210f56290879374857d55a02fe18007fde9febf2ff7c003024f57290b7ab14843ccc00002000000000000019000751ebd237ef79c003121f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,26),(2,38)] 0 54 61 0x156909f860014fbf7ebdfa000000c88bd5ea621e2c5210f57e90bfab74c4fca02429e2c5017f156909fabf4043d5ba42be2ad213f00004008010000000006400060bed89f7b400000c487d5ba627e2c5210f1629087abd4c43c017f162908786001e6ff7d9feba00000c093d5ea621eae5314f57a988788a74318bfa000000801020020000032000dbed750b689000006243eae5216f457a9887ab14843d5ea621eaf5310f27298a7abd4c43c58a421e60000000000000400000c800347d5fe37f6600001890fabd4c43c216f52698a7abd4c43d58a421eaf5310f56e90af800002000800010000032000f83f7e4fbddc00006243eac5210f57a988786d13c443e501014f5788087abd4c43d5ba42be82b5214f00040000000000000006400176bedf9eebd80000c487c215f0c002be7efd7bf40000019117a954c4fd5ea621ea55313f56290879404053c215f0857d5e2021e10af842be0000008811002000000c8000ecec251ef3bc0001890f842deae5216f16290878a74847c56a62deac5210f5629087ab14843cdca42deae5216f57a98879aad4853c000100a00400084000190007d222fe5cc4b40003121f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,26),(2,38)] 0 61 77 0x1224053c448001ffebff7d7000000180a791b4053c9e2029eaf5310f16e90afab9485bc0005002014060000001900035f72f46e00000003121f0c002eef3fd5e740000018127aa8405bc217f56c809f8b14843c002effdf73fb4000001888fab74c4fc313f0843c9e2027eaf5310f0001604801800000000640018374f78f7b000000c487c310f57e90bf922404fc310f40c43c55a621e45d014f0c43c0000100200400000001900074dc1ae77ee000003121f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,26),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.app (Cheap.HC.of h9) (Cheap.HC.of h10))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,26),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed26 : checkOwnerSeed 39 26 = true :=
  Free.cover_seed r39 (by decide) top26

set_option maxHeartbeats 0 in
abbrev top27 : Free.Cover 39 (Cert.seedSt 39 27) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,27),(2,38)] 0 0 21 0x2ba485bd562427e6ae9216f44582a213f080000febbe4fefd77c9d81378400002a54a952244a952c08bd5d242deae9216f57490b7ab84857cd1160a884fcd022421e000073dfa3ce6e8ff5fc447d07a621eae1215f0d60a888fcc20000009fdc13bb827f7e049e600003fddfbff7f47fdfc447d020000036ad9fbb6d5b7f624de661087800007f7feffdfebfb3f111f4344582a213f33000006eff9ffbfe7fefe223e81800001fef67f5ff9fee3226f3000003efedffbff7fefe223e81000000ddba76cdd9b76f022f3445006211f3000001effdffbbf1fefe223e66811210f000000effdffbff5fefe223e666108780000037feffdffb7f3f111f558909f840000007fea7f7d4effac093d519048843d022421e0000005ffbff7f6efdfc447d0422421e18000000feafedfff97ff226f30000000ffdffbff73efe223e8b1213f12a980000007f4f5db5e6faf027f458909fa2c484fd022421e60000001ff3f57fe7bdfc447cd052427e402c223e611210f3414909f80000001feffdfbbfb7f111f0800000003f7febbdf4ff813f9900b088fa844843c442429e421214f41090a7800000006effdefbfe7f111f41c908fa274043d052427e00000000ebff7febfdfc447c842429e66000000007bff77effcfc447d052427e6829213f414909f9800000000eefdffbde5f111f1089087a0a484fd052427e829213f214909f9084853d052427e829213f000000000ceeaef7eede223e839211f14383e017f214909fa0a484fd072423e000000000bef7eeff9dc447d052427e811210f121090a798000000000fdddf9ff7b111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,27),(2,38)] 0 21 29 0x2bd4c43d0215f5649087a1924c5bd5d242de100019800cc0006003303023f57490b79999844843ccc22421e6666003aef1febb67f2f694c447d15ba627eae1215f0857ca0242feae9216f3649087ab84857ca0242fea6c824421eb01217f30c0000efdfb77e7dfbf7f9117a12c15109f9998884853c20000000079b79dbeecf6243e6666001acd9b7be736e7a81c447d5ba627e8ae9216f57490b78b24843d592421eac9210f27490b7ab84857c20004efdf9dfba3bf7e76049e8e1215f57090af8400001760bb05502ec17c487cd1160a884fccc001d37abb7a62fcfbbf888fab74c4fd1592421eae1215f0800089122448812244898117aba485bd5d242deae1215f30800000df8f3be1f57e3f8927988a000000003efddbfeef7f213f00035fefb0ffa7d7eefe223e8add313f5649087a19844843ccc0001ff9ff7feefdefbb888fa221b2091087aba485bd5d242de1ac15111fab84857d0d9048843d1160a884fcc22421e0000ffdf9bbb7aeefdfc447c215f56e989fa084853c9c242be88b054427e610000002dec6f4b7b5bdb121f3331090a79980003bf6fe7fdf3b6b37111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,27),(2,38)] 0 29 33 0xb01217f0c00795fd743d2b8000019137abd4c43d592421e501217f28090bfa094c57d5d242deae9216f0d60a888fcc30000003fd5f5bfff2ffe44de100000000881204489123022f31090a78007bef0eeebdffb377f111f1649087ab74c4fc562427e2c9210f28090bfaba485bc9c242be1b2091107aba485bd5d242deae9216f080001b45bb68a76d16ed89279a22c15109f99a0a000000003efddffeeeff213f41090a780063fe6eccdded9de7f111f085fc3001b9f7ffdf53000000644de8810b7a954c4fc3001ffeeff5fdbffdc006443e1800fefe73efedfcf7e03226f27090af92351d108faba485bd5c242beae1215f57090afaba485bcccccd19048843cc97088853cccccc00496fbb53d09d11ebd888fab74c4fd15ca629e8ae1215f457490b7ab84857d5d242deae9216f08000077fc06fa81dff03812799999998009b7e7eef61ceaf77b111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,27),(2,38)] 0 33 36 0x2ba485bd1592421e64d314f4445649087940485fc3001effff79bfbfffdff6447e501217f37090afaba485bd45d158c007b5e7fa6aedaf3fd7813f86003bf7efdb3d7efdfbfc88bd5d242de6e1215f344582a213f080000042850a042850a18917999800ba4f774194bf1b77f111f0c004d57e9a27c30000018127a934c53d592421eae9216f56490878600373a5ffbae74ff800c89bd592421eae1215f28090bfaba485bd60242feae9216f37090af99ba485bd5d242de6829213f001f696ead4b86f7fefe223e8add313f35649087a0421e1800efdf3f6e7dfbf6003222f28090bf940485fcc3582a223f33333414909f800e3f47ded7db89fb7f111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,27),(2,38)] 0 36 41 0x37688a7842de8af5310f428090bf9ba485bc3000ddffbf4dbbff7ffa644deae9216f57490b79b84857cdc242be6e1215f47090af986c824441e66e9216f3330847cccc007d2fbf1130a317d39888f9b94c53d1592421e886a5316f28090bf9ba485bc5c242beae9216f357090af9999a044843c006daf3fe3d8db5f3bd888fab74c4fd111592421e6a5316f24743e316f37490b7940485fcdd242de8e9216f57090afaba485bcdc242be6e9216f37490b79999999a044843c006cedb3e0aabac7f8b888fa0b24843cdc242be6f5310f0857d5ea621eac9210f456490878421e8ae9216f41298af940485fca0242fe501217f28090bf86003ffdffeabf7ffbffdc887d1c242be61000000fc4ab9d89373f3120f08000000480028000520189279999800c3902b88fdf9b9b5f111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,27),(2,38)] 0 41 46 0x58088a7a2bd4c43c592421eaf5310f0c006f2f79f3cede40001890fab24843cd592421eac9210f08007ffebbe6fefd7fc0181378400152a54a952254a900c08bd592421e6e9216f38090bfab24843cd5c242be66c9210f33000369eed1e715c6f806223e1800dafffb4ffd6000003124f57a98879a382718bf9b84857cdd242de6e9216f56490879ba485bd592421e6e9216f37490b7a0a484fcc3000001f76ddfbf7afc06445e66003ef7dcf8d91fc2fc0c447cdd242de6dd313f37490b79c0485fca0242fe6e9216f38090bfab24843c35c22224f33001b7eedbdbf9bf7f606223eaf5310f37090af9b84857c3001ffeefd5ffbffdc006443e825315f37090afaa32091087998600003ffbb9fd7f77fb0c89bccccc442429e00367fd7bbdf7163bd0c447d0dba627e1887a042be501217f5649087a1a44c5bd5d242de501217f38090bf9999999980053b93d2efdffada03111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,27),(2,38)] 0 46 52 0x15ba627eae1215f0857d5d242deae9216f0c007ffabfd7fefff4001910fab84857ca0242feac9210f57490b79a0f4c43d562427e60004000000000000000c800759a36f7ceedcc001890f862de67d114f514001eefdefdffbdc00006621eae9216f0843ca0242fe10878421e501217f0843c89a62de10879ba4c5bc210f3330843ccc00008010020000000019000ba6e17634cc790003121f56e989f940485fca0242feae1215f58090bfaba485bcd4aa627e6000040001a006040000c8007d77bac3ee1b5b001890fa2124c5bd592421e660002004008000000800c80079ff1fc7fefede801890f8621e610afa2b24843d0210f457490b7a094c57d04a62be1800fff7dfabfdffef803221f38090bfa094c57d5d242deac9210f30c000000edb7fedffd401911f800f3921b6abdebbb803111f36e989fa22042be705214f3649087a140485fd04a62be6421214f33321090a79980071b72de7fdd9a6803111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,27),(2,38)] 0 52 58 0x242003edffffbf37400000cc5fc210f57a9887aba485bc89a629e44d314f57a9887a2000004000010000000032001f67c3fd57bcc00006243e10afab74c4fc215f1649087940485fc9ea621e10af842be10afaae4853d00000000080900000001900063be6eccdded00003121f085fc2001ac9f64db230000006243e810b79154c4fd52202feac9210f26a808fa954c4fd5d242deaf5310f57a988799a00008000008040080003200125beed4f427400006243eadd313f57298a7abd4c43d15d242deac9210f57a9887aae4853cd0001040000048080000190009b6e7eef61ce80003121f56e989f842beae1215f150908faba485bccc00080180200000800019000ebb47faeddfca0003121f58090bfabd4c43cd0a229eadd313f0c006e3dfff7dcfb000019137a954c4fd5c242be1800dfe97bedad7fb0003024f0c007ff9fbd7fefff0001910faba485bd5d242de4e1215f564908786003bf6efdb9f7efc000c88bd5d242deac9210f57090afab84857d572429eae9216f56e989f9a954c4fc000081303606c0d800190001a491600000200003121f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,27),(2,38)] 0 58 65 0x2b74c4fd05ba627e479014f57a988780000210028440000003200136bcff8f620000006243e2c9210f57490b78b24843d522027ea89013f31649087ab24843d20242fe0014fd5f7b7f2000000c447d5ba627e82c9210f27298a7aa0404fc49da029eadd313f28090bfabd4c43cc00000000140000000019000cbf57785d54000003121f16490878621e10af8621e4dd313f16490878421e800bf8621e2b1017f28090bfab74c4fc00100208010000000019000c3902b8cfde000003121f57490b78b24843c314f41649087ab74c4fc9ca629eaf5310f1649087a0b551108f86003af7efdbbd7c00000c88bc52262deadd313f000006000008000000064002e93ddd0e52c00000c487c3001315fa68bf0c000006049e18a7ab24843d5d242deaf5310f52727a314f57090afabd4c43d592421e2e1215f57a9887aba485bc00000004021040000019000f94b756b5c3000003121f1649087ac0485fcc216f085bc216f457a9887ab94c53c00000000010020000019000e2f47dedfdb800003121f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,27),(2,38)] 0 65 77 0xae9216f085bd502021e8add313f0c001fdffbf3fe00000018127aba485bd60242feaf5310f16490878b24843c000040004008000000190007a5f7e62600000003121f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,27),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.app (Cheap.HC.of h9) (Cheap.HC.of h10))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,27),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed27 : checkOwnerSeed 39 27 = true :=
  Free.cover_seed r39 (by decide) top27

set_option maxHeartbeats 0 in
abbrev top28 : Free.Cover 39 (Cert.seedSt 39 28) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,28),(2,38)] 0 0 21 0x1159a421e66600007f9ff3fefedffbfc447d5ca629e81af131127989ad17109f8400001a3468d0a3468d1c08bc200001f96fdf25fbe5bfe049eae5215f080000166ff3f96c9ff7f8937980000eeff8eea7d7feff111f4080000373aa6e5555cea98127a22d17109f84000017f2bb94fcafe57c087c5c222be8200001efffbfa7dbffffc05bc200000cff759f6ed3fdde049e6100000016b65a96eb5adf024f300000fdff8fb2fcefdfe223e61800003fd5efeaff75603223f3445a2e213f40a9087800003ef7cffbef7feff111f330d9858883d057898853cc4a429e000007bff3fefdcffbfc447ccc2000001fe79bf4f73f9ee049e6615210f3000001dff9bf7febedfe223eacd210f5669087986000001dfbb3efdfbf7ec88bc2000000fdbdff5df97ffe04de88b45c427e6682d213f000000ddf9df5dedfcfe223e6688b45c427e10000003870e183870e1f022f41290a78000002ffcdfbff77eff111f3340a9087a0af1310a78400000000a3541aa8d14c487c0000007fe7fd7fbdf7f888faaf4853d030000001ff9ee7dffbfd644de660000000ff3feffdf7bfc447ccd05a427e0000001ff3feffdfbbfc447cd02a421e24d016f345e90a7aaf4853cc00000017e7fdf7af37f888f9a054843cccc0000000bc7fdffbfd7f888fa054843cd05a427e825214f00000001f9ff7feff9be223e642d213f4e46111f0843c210f21290a79800000003cdfbff7fe7f111f3216909f86000000007bfedff5befc89bcc00000000e7fdffbf75f888fa054843c84a429e491014f1169000000000affbeffd7df026f40a9087a054843c0000000067fdfbbfa6f888fa0f4847ccc0000000027fdffbff77888f88b484fd04a429e415210f41290a798000000000dfbff7fcf7111f33221a111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,28),(2,38)] 0 21 29 0x2bd214f57298a78421e180038e6fee271cffc003226f28290bf86003ffbffd3fe7ff7ffac887d5da42deb05217f57290af9abb485bd5da42de8e5215f333333001e7f97f8fa192ffd4e223e62cd210f40c003ff77fb7fd7fee001910faaf4853d5da42de4ed216f0c0037fffbe7fd7ffeffd911f84001f6bdfe97abdaf7fbc093c35a2e223f30c00001fbf76fd7bb7efd91179894853cc003b3f5b66fd6f3fe7f888f8b34843c310f085bd15ca42be4e5215f3330004afdff9ff6f6ffdfe223eacd210f0c5bd0d5da42de6aed216f546616210f57690b7aa330b1087ab94857d519858843c2000001bccd3711e6f33e049e100000009fe4fba7f93ff121f340a908780017daefce893f7aeff111f15a9887ab34843c9da42de4ed216f546616210f57690b7abb485bc2000002d72d5a61eb5cbe049e82d213f31269000000000eefbddfdfdb120f0000ffdf697f5beffcbe223e279317f0d7898893d5da42deaed216f57290af999a054843ccc0003ff7fe7ed74bd777888f8b94c53d11159a421e83d310f57690b786cc2c441eaed216f3331290a79980001365fcf7bf77f6db111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,28),(2,38)] 0 29 33 0x452a989fa2141485fd04240066ff7fd0ccfeffa98c49bca0a42feaed216f57690b7abb485bcccccd05a427e66825214f33003efbd7d87339eedc0e223e88af5310f440857d59a421e505217f428290bf941485fd5da42de1b30b1107ac1485fcc20000065930c9164cb266243e66661800000006e3dbfffde7f226f33000c6e4bb9eb7ee9b9b6223eaf5310f57290afaab72b189fa22b34843d59a421e1801efffd7efebfffd803223f28290bf86cc2c441e1b30b1107984000008dffb1aff437fec493ccccccc00bb3b2be6f5fdaff45888f86d94c443eae5314f45669087ab34843ca0a42fe505217f57690b786cc2c441eae5215f27290afabb485bd5da42deae5215f0c00fff7ffb7f1ffefff7910fab94857cd5da42de61000002fdfc3e3df3f87f126f30c00000035f7f9bfeb7ff9137999801d6de3dc0c0ed6eebb111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,28),(2,38)] 0 33 37 0x2b74c4fd115ba627e8505217f57a9887abb485bd03003dfceefc7f7f3f8006447e8825315f28290bf941485fca0a42fe1801b9777f8b72eeff7eb226f27690b79999800e1361689fbfb77eff111f435669087a2b34843d59a421e1801ffeeff6dfbffdc003221f41298af941485fd5da42deaed216f57690b799999a0b484fcc00f1d56be4ddf73eb6f888f8621e10b7a1a44c5bca0a42fe2cd210f28290bf84002ed3e351a6c6bb4f8c483d5da42deaed216f57690b79394857d5da42deae5215f57690b799b54c0000fbfff739f7ffff79137a394857cd114828847cc35a2e223f33003ebbd5b8884d6addee223e8681801ffe7ff6f7bffc0003221f557a3e310f41298afab94857c36616220f0d9858883c3003bf7efd9af7efdfbf6445eb05217f0d9858883d5da42de661ad17111f99980177d6ee0e2b7e7aeff111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,28),(2,38)] 0 37 42 0x2d9211f57a9887a1bc4453cdda42de8af5310f56690879bb485bd04a62beaed216f28290bf941485fc36616220f30d9858883cccd07a423e600509bb553fefd9f530c447cdca629e86ed114f43669087a2b34843cdca42be1b30b1107999a854843cccc00d8bf7bc6fdfd9fb51888fa1bb485bd0dda42deacd210f37690b786007f4fdae3fe9fb5d00c89bca0a42fe1801dfbf7eccfbf7efdfb222f37690b7abb485bd5ca42be6ed216f08003f81d2e77d03a5fed81379a22d17109f9b94857ccccd05a427e66006de7abf194335de98c447d5ba6007df33ef99e7800000c48fca0a42fe2e5215f57690b7ab34843cdc2429ee5215f47290afabb485bcdda42de18006ffff7e7fafffdfff223f3315e26214f330c00000003b3fdffeff77910f801f7caffc3e87f76eff111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,28),(2,38)] 0 42 46 0x4084fd111159a421eacd210f57690b79ab34843cccc00b1f72ba5fd7f3ff01888fa2b34843d4aa627eacd210f40c00fff7f5b7fdffefe01910fabb485bd59a421e6ed216f57690b799b623180067effba4f33f7fd03227f38290bfab34843d59a421e1af131127ab34843cd59a421e6acd210f333003ef1dd50d84b8fd406223e881887ab34843d5da42de6ed216f566908799bb485bc36616220f33325a2e213f3350a908780156beddcdf3f67f483111f37a88a78621e886ad316f34898b786007ffbfd9bfefff7f80c887d59a421e505217f37290af9bb485bcdda42de6ed216f38290bf9bb485bc35a2e223f33340a9087801d7caf2ca716d6fec3111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,28),(2,38)] 0 46 51 0x67d114f0c43c216f5669087aa3d1f188799800009400000040000032003cad5ff1ff776f8006243e10bf99e4453d59a421eaf5310f328290bf9ab34843c3003ffdefeddf7ffbc006443eacd210f57690b79c1485fd159a421e6acd210f342a989f800000410001000000032002edb4dd8d02ded4006243eaf5310f56e989f8b34843d4ea229eacd210f152908f9bb485bcdda42deacd210f28490a79394857ca0a42fe6ed216f5669087ab34843ce0a42feacd210f37690b799abb485bc5ca42be61800003fbd6fdbff7a003226f0000010100200000000640070f024c0aa995fc00c487ce12229e505217f23c98bf941485fcdda42de1801ffefdf4ffbffdf803221f37690b7a094c57c84a429e6825214f33333003eff59b9fa4f2d5006223eaf5310f4158980174afebeef94000003226f37290af9b94857d11159a421eacd210f0c00efdfa776fdfbf7c019117a094c57c91c938c00ff37d7e6f9fcdf6018127abb485bd04a62beaed216f57690b7999800b13647c97bf77d403111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,28),(2,38)] 0 51 56 0x15ea621eae5215f52a989fab34843cdea621ea55313f56880bfaaf4853c00004404010002000019001765657cdfbfb00003121f152908fab94c53d59a421eacd210f28290bf941485fd5da42dea91017f5669087ab34843d5ea621eaf5310f152908faaf4853cd5da42de6a4d314f0000200000810000000640075b38f70303b50000c487c316f34488a786007b4ddaebfe9000000c89bc56a621e6f5310f56690879394857d5ca42beaed216f0c008d1a3460d1a34000181179424853c9ca42be505217f22c98b7862de505217f0c00eddbb766ddbb7000181179bb4c5bd5da42deaed216f355e90a7998000080008000400000320024069a01e773c00006243e1b653110fab94c53c210f0c00f37d7e67edcdf80018127941485fc54a02feaed216f38290bfab34843cd59a421e83d310f47290af9800000000000002000032003e7f17f8fa592e0006243e18878421eaed216f0c00fff67fb7fdffec001910f86007ffb6fdbfefff6000c887c210f47290afabb485bc3003fdfb7f9fe7f7f0006049eab5213f30843c00004000012000000019001f67496cdbbde78003121f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,28),(2,38)] 0 56 64 0x57a429e1b653110fab94857c3003bf3efddbf70000006445ea85013f57290af840057febff1fea000000c087c57a429e2bd214f001abbd7f9ff20000006223e1801023468c1a34000003222f28290bf8ad484fd51a027ea85013f570809f8b34843d5ba627eaf5310f57298a78ad484fcc00f3e57fe1f42000001888fab74c4fd5ba627e505217f0c43c310f15a80bf8621e1887ab34843c000900b0300000000019000e136168dfbe000003121f35669087abd4c43c8fa029e4e9014f56690879800104028040000000032003c755af9777c000006243e188793d4c43c8ea029e2cd210f57c8087842de10b7ab34843c216f5669087842de60000080080200400000c800faef56e2a13400001890f842feae5215f52a989f918404fd5ca629eae5314f58290bfabb485bcc0004018014000000001900156dcff46a9ec00003121f0857d59a421e10af842be10af99800080140280000000032003eebd7d87b39c00006243eaf5310f40857d59a421e505217f28290bfabd4c43c00c4008110400400001900063325dcf7bf700003121f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,28),(2,38)] 0 64 77 0x5ca42beaf5310f56e989f8b34843d5ea621e2cd210f56e989fabc404fd5c2027e0004400a00000000000c80021376ae7fc0000001890f842fe10bf8b34843c9ea621e2cd210f000140200400000000064004c5fbdf37e8000000c487d5da42deaed216f23e80a789394c53c9d2029e505217f57690b7ab74c4fd60a42fe222000fe7effbfe8000000cc5fc00002000009000000019001b79eafc6500000003121f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,28),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.app (Cheap.HC.of h9) (Cheap.HC.of h10))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,28),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed28 : checkOwnerSeed 39 28 = true :=
  Free.cover_seed r39 (by decide) top28

set_option maxHeartbeats 0 in
abbrev top29 : Free.Cover 39 (Cert.seedSt 39 29) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,29),(2,38)] 0 0 15 0x19a004857c3000000f9fdfcffdc7ffe447e601215f418909f8000005ffaff3feef5ff111f3330090afa004857cc0242be8b11000000017dbeff4efb7e04de619210f0000003ff5fafbdefbee223ea19210f345c909f9840000005fe9b9fdb67fbc093c213f0000003ff1fefddb7bfe223e61ae19111f9a864843cc32421e610af8000000ffabf7fef59fb111f356090a79840000000240100090048c487c2000000064c983264c996045e801215f0c0000003f77fbff5f7ef910f9064843cc0000002f97ab7f3f6ff888f9a004857d032421e819210f340090afa0a4853d032421e0000000feb7dddbed5fc447cd052429e6429214f21490a7840000000259652eb3875c08fc0000000b57faff7fcff888fa0a4853cc852429e495014f0c00000006f5fbf7efcfb9117842be00000002ebfdefbfe7ec447cc852429e829214f40090af800000007aff7feff4ff111f40c90878600000000dbfd7f7fbd8c89bcd062427e801215f21490a7a064843c0000000116fbfd7febf888fa064843d032421e1000000001eef1effffbf027f0800000000d7dbff7fadb81378427e12723013788c484fc00000000d5fbf77dcdf888fa104847cc462427e000000002bfdffbff77c447c30000000005fedfff6fc6447e495014f40090afa064843cc0000000017fbff7f4f7888f99204053cc0000000017fbff7befb888f842be819210f21490a7842be10af8000000000fd7febfdeb111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,29),(2,38)] 0 15 24 0x2ae484fd4ca623eae9215f0c0007bff7d7fbeffdf79911f93c485bd5e242deaf1216f0d70c888fc80242be1800003efdebf7cf5fbf7222f30001efbbf5be3b8ffbfe223eab9213f0857d15a2421eaf1216f27490af86c054449e88b864427e629214f0800000001d7f3a7fb4ef813f842be00013e6febbdfbbfe7ec447d47a621e6a8b864427e6619210f00007fbff5fefcdffbfe223e86a6e80442be1b40d1107aa3a0110af8400003fd6f3f8deff5bdc093cd095038847cc0000feffd6e3bd5feff888f986d034441e100000ebc5cd70b9af173024f23602a214f308000006ba835940aea0d811f84000000037abdbf5fd7ac48fc00007effc77bfe6feff888f9a304853c35c32223f30090af8400000ffc79fd8fbff1fc093cc32421e895114f00000f3ff5beefdfbbfe223e8682c054429e201215f53681a210f0800000024a1210920495890fa304853cc32421e00000f6febfdfb9bb7fc447cc35c32223f08000008d1a3428d1a34781179804857cc52429e1087800001dffaff7febecff111f56890878621e61800000ffeaff7ff9ffd3221f43681a210f08000005f7b3baf767def8127a004857d00242be100000072e4cb172c5cbb022f308000007b775f2efaeddf81279800000d5fad337e5fdff111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,29),(2,38)] 0 24 30 0x180044922481208000003021f57a9887a934c53ca1242fe81800b9dd7fe973bef8003226f57890b7a3a4857ca1242fe10002fb17d8be05f62fb3021f58490bfabc485bcd5e242de6f1216f331490a7801ed2dd5ad70deffdff111f1689087abd4c43c215f0c0066bc14c57829980019107a2bc485bc3681a220f0c006dfff6d7fa7ffdbf9911f9004857d00242be629214f30019df9eb5febfdfd3fe223e2d1210f44457490af99864843ccc0027fe7fd7fb7f7beef888fa21894c57c9e242de1b40d1107abc485bd5e242de8f1216f437402215f57890b79984000006fbe8fccdb7d9fc49bc2000000b9e5ce2e7173ce243e619210f30c88a78002ffdda8f9578bfdef111f57a9887a954c4fcc9e242de4e9215f0da068883d1170c8c00003ff777fb9f7ddff911f9004857d172427e6831213f30090af8000fddff27f7be79dbf111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,29),(2,38)] 0 30 33 0x18af8b44843c572427e2d1210f28490bf9bc485bcdd242be1b40d1107942485fca1242fe6f1216f37890b79bc485bc200004e627112909cc4e6243e61ae19111f9986000000077aedfbf7efdc88bc452429e10af8018ff9bb2337b6779fb111f0c57d5ca629eb0d315f28490bf9434c57cd5a2421e66f1216f57890b799a004857ccd052429e801215f0843cc00e7eafbd3e93f1fa7d888f8b44843c5a2421e30d315f56890879434c57cc9a629ead1210f327890b786d034441e1803fafeff6fe5fdfefe3226f30801bfe3f7f472ff8fdff8127aa340d1087ac2485fd5e242de688b864427e610000000198004c006603023f3340c9087998006d3dfa2ce2b8df5f3111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,29),(2,38)] 0 33 36 0x58698afab44843ca1242fe509217f28698af942485fca1242fead1210f28490bf8600fff7ff9b7dffefff0c887c3681a220f28490bf9bc485bc2001b3cd9e48e3679b3ce043e10024c993264c193264cb022f57890b7aa3a0110af98400001bfeaa6df7bd5cdc49bc3681a220f3333005d27bba18a5f8dbbee223e2d1210f38698afabc485bc216f56890879434c57ca1242fe4e9215f0c01effff7f76bfffdfff911f99860000fffebbadfdfd7fdc89bccc20000020a050402828146247e66600d8df7fcbb55d8f57fc447d61a62bead1210f28490bfac34c57d5a2421eae9215f0c00ffffdf77bbffff7e1912793c485bd5d242be4f1216f58490bf86c054449eaf1216f330800001d74d3aa9b75d3781279998f4c00000007b7baf8ef6ff9137803ebbdd60f70dadddff111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,29),(2,38)] 0 36 41 0x42fe6e5314f3689087a954453d61a62bead1210f28490bf9b44843cda2421e4e9215f28490bfaba4857c2006f777de4eebdddf7a6049e4e9215f42a80b7ba4857c3681a220f333425c32213f33333005d378bb1a663c9bbc6223e6e9114f37488a7842be108786e8a4249e50d315f0c018b7ffc4712fff89e181379bc485bd5d242be1000799ecf03d1e67b3cb024f357490af9999803aef97f8bb5eaef9fb111f3789801f95ff7e2b00000003120f37298a7989803e7feffe7f5c000003310f37490af842be70d315f56890879c2485fc9e242de509217f30e9803fbb7fda7f76ffb4f3226f37490af999301510a7999840000011fe8a1fd947fbc093ccd062427e660071b72de1fdd9a6b37c447d5a2421eae5314f0857ca1a62be1087aba4857c9e242de1803ffdffeabf7ffbffd3221f57890b79999864843ccc32421e666610af803aef1feab77f2f694b111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,29),(2,38)] 0 41 45 0x33288a79842bea4d314f37890b79b44843c210f35806630077d3be1df4efa70006443e6f1216f28490bf92392718013d4321a864f50c903224f40e980218b7db0c316fb6103126f38490bf93c485bcde242deae9215f30c000003e9f7fb7fd7f81913799999803ce48e9aaf7aeee003111f37c88a7abe4453d61a62beb0d315f47490afac34c57ca1242fe1003f56ffcadf7d5bff83024f57490af9bc485bcdd242be6f1216f0c001fbf7ef5fbb7efdc191179999998026df9f9ad873abdd83111f37a88a79bd4453d5d242be6f5114f0857d5ba423e108f9bc485bcde242de10879bd4853e1a62be6f1216f3689087942485fcde242de1b721110f942485fc36e42221f47490af986d034441e841211f33330061c815c47efcdcda86223e2d1210f37490af9434c57cda2421e509217f368908786d034441e509217f57890b79ba4857c200000224489022448906045e661087998036fddb727f37efec43111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,29),(2,38)] 0 45 49 0x70d214f52698a78600ddff63ebb9fec6000c49bcdd242bea85017f37890b79bc485bd61a62be709217f21490a7a2b44843cd052429e6600fbdf67e3647f0bc00c447cdca629e1803effe9feff50000003120f47490af842be6f1216f28698afab44843d1d242be509217f2689087ab44843cde242de6180002bc9847930af2003224f0d70c888fcccc01d66ccbd73bb73d401888f9b44843cdd242be66fd213f37890b78421e1803fbfdede7f7fff8003226f28490bf9bc485bce1242fe6831213f333330071fa3cf4fedc4fd806223eb0d315f085bcdca629e6f1216f28698af942485fcde242de1003ec1bf60df306fd803023f0c01fddbfbc7fbb7ffb0191379bc485bd5a2421e709217f5689087ab44843cd5a2421e6af1216f333454908f999803e97df1898518be803111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,29),(2,38)] 0 49 54 0x600b2fdfb69f9f000000c483d61a62be509217f28490bf942485fc3007bfebdfd5effac0006447ead1210f47490af9344843c017f38490bfabc485bd0d15e242de600fb49756b5c37b8000c447cd0a229e6e5314f0843cdca629e10af942485fc210f0c01ff703fe603fdc000181279434c57c9e242de10878421e1803fdf3ffaef7f7d0003024f38490bf998014ee0f4abf7feb0003111f16890879a04453c210f28698af942485fca1242feb0d315f3330079ff1fc5fefede0006223e10bf99f4453c5a2421e610b79c2485fca1a62be90d315f56890879344843ca1a62be70d315f38490bf9bc485bd5a2421e709217f37890b7a199a22a4847ccc0125be6d47427446001888f9b94c53ce1242fea79114f53c88a786dd54443e2a9211f56890879ba4857c37eba223f37490af942485fcde242de6f1216f37890b79ba4857ce1242fe66add313f568908799998032cd16f2d4756b0003111f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,29),(2,38)] 0 54 59 0x3007c4bf35d9af8000006443ead1210f0857c215f0857c215f005fc58202fe00bf802fe4e5314f0857c215f0857d1001f55eeb07b86c00001888f862be70d315f15c909f8b44843ca1242fe6f1216f0801fbbfddf6ebf700001810fab44843c9e242de509217f37890b79134c53cde242dea4d314f30031ef37646ef6c00006223e18afab94c53d61a62be509217f28698af9a964043cd5a2421ead1210f3440039f2bef4fe4fc00006223e2d1210f34888a79a44453c552423e50d315f42698a7ab44843cce1a62be108f92a4847cc37eba223f56890878aa4847d10d172427e68001b477e8b38ae20000c447c582429e6e5314f1689087ac34c57c300643dfc85be90000006049eae9215f57298a7842bead1210f25724e314f0c01f7b4fbd279ed20001811f923d6918879434c57ca1a429e50d315f28490bf9434c57c3725e023f0801fff7f772ebffe0001813f870d84449ead1210f344346090a79980042c42e23776400003111f = true := by decide +kernel
  have h11 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,29),(2,38)] 0 59 65 0x582429e2ad30065bffcb5fe80000006049e4e9215f0047c8fa029e50d315f27298a7942485fc9da029e2d1210f0035f787757ee0000006223e6f1216f16890878ae484fca1242fe2b9213f15c909f8b0405fc017f005fc5a2421eae9215f15c909f98034d79ff0ec68000003111f0800577ff9f4b800000018137ab44843d5d242be10af9434c57c912027eb09217f532808788600fb7dffebbdf000000c093d5c2027e60071b72de3fdd000000c447d5a2421eae5314f0857ca1a62be1087922404fca1a62beae5314f0dbaa8887c5a2421e00e9bc7faaddf800000c447c216f5689087942485fc216f57298a7942485fc9a2421eb09010f18698af93f4043c216f085bd61a62be1bf5d111f842deae9215f005d27bba1ca5e000006223e1bf5d111f98b44843d5d242be50d315f28490bfa99404fd5a2421e455014f5689087a18036dcdee2f775800003111f = true := by decide +kernel
  have h12 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,29),(2,38)] 0 65 77 0x2c1214f16090a7aba4857c315f0c57c5d242be009f93c485bc582429e1087862be47d014f128280a79304853c9e2029e18af8b04853c315f0021c815c47e00000006223e10bf8ba4857d522029e489013f085fc49ca027e10bf842fe009bf76de9fc0000000c447c217f17298a78b44843d44401bafdff77fb00000019887ac34c57d4e2021e509217f23c80a78b4405fd612021eae5013f28490bf8b44843c36eaa221f17298a788bf5d109f80269bc5d8d320000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,29),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))) (Cheap.HC.app (Cheap.HC.of h10) (Cheap.HC.app (Cheap.HC.of h11) (Cheap.HC.of h12))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,29),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed29 : checkOwnerSeed 39 29 = true :=
  Free.cover_seed r39 (by decide) top29

set_option maxHeartbeats 0 in
abbrev top30 : Free.Cover 39 (Cert.seedSt 39 30) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,30),(2,38)] 0 0 11 0xd1178d884fd00a42be100000002f696bcbde5ef021f20e9087840000001f6bdbed7bbdac093cc8a600000003ebeb7f978fdc89bd03a421e245211f11a909f80000007f4e6ff5fea9f111f311690a790b4853c4a202fe42d214f30290af8600000007fbfbf9ef9ffc89bc46a427e235213f00000007edf9bfaf47de223e681d210f3454808780000000d6feffdffbff111f0843c210f20080a78421e805215f41a909f80000000f6feefdff87f111f0c00000001b3f7efdfb719117990b4853c86a427e8a1013f0800000003f6f7f6f7f5f813788d484fd06a427e835213f40e90878000000072fe79dfe2fb111f0c00000001b266deaff0191378874843c43a421e42d214f40e9087912405009f8600000000bbfaf8eb7dfc89bc85a429e21d210f41a909fa014857c20000000078fd3f5fe6ee049e1000000003aeedf7ff55f026f40e90879814857c215f000000006dfd71bc206e223e100000000048812244883022f321690a79054053c952029e12405011fa0d484fc85a429e235213f40e90878000000012fe79dfe3bb111f40e908790b4853c446a427e235213f11a909f8000000006feefdffa5f111f1080000000036e4ffdd9f781279311088f88b4853c842029e255016f0857c215f110e88b79a2d00b78874843c46a427e10af8000000002fcdfd7a3e7111f11a909f8874843c85a429e42d214f09202808fc822023e622d214f11690a78000000000fc5bd7f9bb111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,30),(2,38)] 0 11 19 0x10ccc35e36223f30290af9004c00003c9857930a7261591279814857c210f0000087fedfdfd9ff3fe223e8ad211f33330e9800003ffb4fefff779e3226f30290af9004c000017feb6f7d69ffad81279814857c210f0000007fedfdfdaff3fe223e855313f0d78d888fc3000003ffb9fdffe7ff76443e805215f40290afa014857d03a421e805215f31690a7800001bff4eeff9bebdf111f333308000001932644992264d8117a22f1b109f9814857d00a42be81d210f11690a788b4853c000001fbb7f7fccbdf9888faaf484fcc20000007feccdfdd9ffbe049ea1d210f20e9087860000000273d3be99e4ec887cc3a421e000000ffdbdbfd7befbc447c20000003e2899c87c710624de8bd213f45e909f9014857d03a421e255100000003f05dfe86e4be04de10000000038fac7de3e73121f084fc000001ffb3d7fe7bd9f888fa0d484fccd00a42be81d210f330e9087a324c0000007bb5f7d3c9ddf813fa074843c000000e7b1f7fef1dff888f9a314853cc017f46290a79074843d00a42be610a78000000fe2febd9fdbfb111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,30),(2,38)] 0 19 25 0x222b14853c300006a7604f8d5ec000624de4ed215f08000dbdefa5f35bdf5b1813793b4857d4978d884fd4da878843c80a42be405215f3333331690a7800167bfe2feb99f5be3111f55e909faaf484fd57a427e18000d3be9cf4eda70003221f441298afab54843c30000dff5edfdbbebffc644de46ec0c42be10000a772d2b869dcb4ef023f57a90b7abd485bd5ea42deaf5216f330e908784000000ebf3fbd7edffac483cc5a429e6660003e873d8a97779e1fc447d03000072fb85dcbce5f706443ea2ec0c42be1af1b111f9814857c200000773a8ec755dceae049e8bd213f50e900000001eebecedbd97f126f414000000003dfdfdeffe7e423e805215f0000ff7fecf5fd9ef67e223e82ad47c6000040eb3283d464000c883cc200007e7ebdcdd6f9fafe049e100000799ecf23d1e67b3024f0400000000f7f21afe43d81279a84453c00017dffb7b7faffdf7888fab54843d05a429e6180000ffaf6fedfb5ffe3226f445e36213f40290af9014857d17a427e8c5214f40290af98b4853c0000fdbdb3f7bcfadf7888fa06bc6c447e10000079af8f25f1e6be3024f40290af9014857cc0a42be605215f30088a780000fbff4eeff9febdf111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,30),(2,38)] 0 25 29 0xadd313f57a9887a2bb4857c8dd958c5bd03003efffd79fd7ffef00644de1801bfffdf6febfff7fe3223f0c0039dffff5f13ffffbf9137abd485bcc3000019bef1dd733de7be24de66662d214f31a909f98b4853cc00e7e9d7b7f556b5d2f888f860035fffef3fb6000000c89bd5ea621e1800f3bbffebe57ff0003226f4431298afa3b4857c36a1e220f57a90b7abb4857d5ea42deaf5216f57a90b7984000001830208183060cc48bcd72229e0037ee631aea7d7feffc447d444002fbfdff7f3400000198a7ab54843d5ba627e8ed215f14698b793b4857d5ea42deaf5216f08001ffd5bf7a37ff56ff8127a1350f10879bd485bcc300000dffedfddbbfdffe44de405215f40290af98600000016bafbbf2cb5fc09fcc3a421e235213f31690a780053faff27ccd9783ef111f0c000dfec6f7630000001911fab74c4fd5aa421e4ed215f0c000b162c10b122c58b19117abd485bc2000769dfb4edca77ed3e047e10002bff7fefc77effffb026f436a1e210f52622e214f445e36213f30d78d888fcc80a42be61d210f31a909f98001bfbfd674d607bbdf111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,30),(2,38)] 0 29 32 0x16290a7862beaed215f16a9087ab94c53d5ca629e8ed215f57690afabd485bca1a42fe50d315f28690bf8601fc787f8b03f1e0000c093ca1a42fe50d217f30e9807d4fd2a0f89fa551e3226f27690afabd485bc36a1e220f547606215f0da878883c3000005ffed78cbbfdefe44de666180000007be7cfdfbe7ef222f11690a7a0d484fcccd03a421e0020265fcb71e76d0d8c447c58a429eb0d315f16a90878c34c57d5ea42deaed215f57690afab94c53ca1a42fe50d217f28698af8c34c57ca1a42fe50d217f08019fe5feb733cbfd7e18137abb4857d5ea42de64bc6c427e1000074ae3ee85c7dd2bb120f0400004bfa25f112fe897811f999840000000142810a14285c48bcc3a421e835213f33340e908780080997f2de79db4363111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,30),(2,38)] 0 32 34 0x28bd511887943485fcdea42de50d217f0c02e9ddbfd593bf7800191379c34c57c300f7fff3fdedfffee006447e1807ffbfddef6fff7f803221f57690af86d43c441e4f5216f0c015bfefe12b7fdfcb5189379bd485bca1a42fe1b50f1107943485fd5ea42deaf5216f3325e36213f3330c0000000ff337feffd6f9137999807df298c6a21f5cb87f111f17298a7abb4857c61a62be100501680b400a0000003021f28698afac34c57c300fcd3e6bd35f9a00006443e50d217f28698af8c34c57ca1a42fe6d5210f28690bf8601be71bbf9e38ddfe00c897c300f7fffbedf5fffeffc6447e50d217f37a90b79bd485bccc36a1e220f57a90b7998600003717d3ebee2faffc09bccccd00a42be6805215f41a909f998064f028f6b08a52b81f111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,30),(2,38)] 0 34 36 0x10bf8601915ebffb32a000000c49bc216f37a90b79934c53c300ccaf5ffd995ebe000624de50d217f28698af943485fc9da42be1806e5ddfe6dcbbbfdfa3226f28690bfabd485bc200bf69dfb4adda77ed3e047e1006cffde6ed8ffbcdfb3026f526a1e210f3517606215f52622e214f3080000321190848464233890f99014857ccc3a421e6835213f3300ba6f4ea4a99c07679e223e2e5314f0c57c5aa421ea2f544621eae5314f47690af943485fd5da42be1807ffbefdeeefff7c003221f28690bfabb4857d5da42be6f5216f0801496a4b524292d496b890fa1350f10879bd485bccc200001a92d494a4b525ae243e805215f3320290af9840000001bf9bb0fb7bb7c49bd43a421e235213f311a909f80191faf726cdc93036f111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,30),(2,38)] 0 36 39 0x28698afab94c53d5ca629eb0d315f28690bfa3b4857d5ea42de18077ef5fbe7efdfa0003222f0c03f178fe2317c5e0001812793b4857c9200d884fd5aa421e1802d7fa3f65aff47fea3126f57a90b798bc3b1805f3bfffe3e77ffff7f226f57a90b7abd485bd5ea42de68d43c421eaf5216f333350e9087a324c0000017bb1f7d3cbddf813f9a074843cccccc03a590e7a14296f1c0f888f9c34c57ca1a42feb0d315f37a90b7a3b4857d1da42be50d315f28690bf943485fd61a62be50d217f28690bf943485fd5da42bea8e49c601f21efe42dbc87bf90c093c9da42beaf5216f347606215f0d78d888fd00a42be805215f33333311690a780386187e23ebd9d5be3111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,30),(2,38)] 0 39 41 0x2bb4453d5da229eaed114f57688a786e15c443e6d5210f0843ca1a62be50d315f37a90b7943485fcdda42be68e0cc601f3a7fbcbe34ff7bf8c09bcdea42de6ed215f37a90b79bd485bcdda42be666668bd213f46290a79999a0d484fc0322f9a983579e32c91888f8bb4857cdca629e70d315f38698afabb4857ce1a62be18018e8b31c1663a20003124f56a90879434c57d5ea42de50d217f0c03fafeff27f5fdfeff19137abb4857c2006ff7ddf8ddefbbfdb604de1007fbb3ff466feecffdb024f57a90b799860000fffd73dbfdfaffac89bcc300001fbfd9fd7f3fbff644de6661800000009cf4efa7793b221f340e90879805d8d85f076f41f52e3111f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,30),(2,38)] 0 41 43 0xb54843d5ea229e18075edffeedaf8000003120f57a88a79c34c57ce1a62be6d5210f37690af8421e18067ffafcefedf9f0003120f37a90b79bd485bcdaa421ea1d3009c73ff4938e7fef20644de6f5216f0da878883ce1a42fe6f5216f37a90b7abd485bccdea42de6ed215f30c00007efd73f7eedfbe1911799998064e838e4b81a5fe983111f17298a79bb4857c5aa421e6e9300fb9ffdcdfce0000006247e10b79964453cdea42de1bc2d09279c34c57c30007ac4a0d59941e0006241e13c2d09278601ffefbf5bfbffdf000c887ca1a42fe50d217f37a90b78601ffefff53fbffdffe8c887ce1a42fe6ed215f3333333311690a780190d85b46ef79de2c3111f = true := by decide +kernel
  have h11 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,30),(2,38)] 0 43 45 0x16a9087862be70d315f33288a7842de6ed215f37a90b79b94c53cdaa421e6fd214f8698af86007f773eb8faef7c000c49bc300febf9f5dfd7f7f800644de50d217f28690bfa874c02f991eda5f323db48191378401ff1f7ee3ebfc7dfc0c093ce1a42fe6ed215f3333333300321b0b68ddef3bc406223e2d5210f370908f8601f3cfde7af3e000000c487ccc2229e50d315f57690afab54843cdda42be10878601f3ce9e78f3e79c000c487c9ea42de4f5216f36a9087943485fc3005c52e28514b8a5c506443e6f5216f0da878883ca1a42fe6f5216f37a90b79bd485bcd5ea42deaed215f30c00007efcf3f7eedfbc191179998064e838c4b81a5fe983111f = true := by decide +kernel
  have h12 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,30),(2,38)] 0 45 48 0x38698af9c34c57d5ea42de10879c34c57ca1a42fe690c4c62be4d5210f38690bfa3b4857cdea42de1807e6bf15e9afcd7e003221f56a908799999ab54843ccccc03a7f9cf8391d231c01888f8bb4857c5da42be90d315f28698af9b94c53cdea42de18001a114c0040d080003227f37a90b79434c57cdea42de50d217f0c03f9faf73757e7ebe018127943485fc300439100801c8804100604be1807ffbfedef6fff7fc03221f37a90b799ab54843cd5aa421e66682d214f00bb1b09e4ede83ea006223e2d5210f38088a7ac34c57cdca629e6e5314f36a90878601f9a7cd7a6bf340000c887cdea42deb0d315f0c03fbfdf9e7f7fff80019137ab54843c300efdfba7cfdfbf7e006445ead5210f28690bf93b4857cdea42de6f5216f57a90b79998600006ffd7bfbfedff80c887c35e36223f33333340e908798060dc3466cce9925003111f = true := by decide +kernel
  have h13 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,30),(2,38)] 0 48 51 0x10bf84004cd9b362c98000000c48bccfa229e67d114f37a90b78600c1820608183060000c48bce1a62be6f5216f37a90b78601fffdbfdbfbfb7f000c09bc200fff3dff9fdfcff8006047e70d217f57690af8601f5ff9febcbffbf000c89bc3004f50c9e8193d430006449e70d315f456a90879a8f4c000003566507acca001910798055af87d464770fc003111f099ab849bce22229e711114f38698af9c44453ca1a62be711214f38890a79c44853cd1c938c03738dae71b5ce3000181279c34c57ca1a62be4ed215f0c03fd7fbeb7f75fff001811f9c34c57ce1a62be882d214f333330070c30fc4fd7b3a8006223e70d315f0c03effeddb7f7c00000189379c3485fce1a62bea4d314f37690af9c34c57c300335e0264bc14cc0006441e1807fff9b94feffb70003126f37690af8601ffefe77bfbffdfc00c887d5aa421e1803264c992264c993003022f38698afac34c57c300fcd7e6bd35f9afc006443e6f5216f38698af9bd485bd5aa421eaf5216f3333342698a798074b218f42852de3003111f = true := by decide +kernel
  have h14 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,30),(2,38)] 0 51 54 0x10879a24453c300fbfe5ffdfcb0000006241eb0d315f28690bf943485fc300fcd2e6bd35f9a00006443e50d217f0c01b76936e5a6ddb000181279434c57c210f28698af8601dfbd7af9fbf7e8000c88bc55202fe10878421e6f5216f43457a90b7998421e660193c0a3dad22948000c447d50a229e50d217f37a90b7943485fca1a62be50d315f48698afa3b4857c9aa421e4d5210f0803ffbdff97f7fdf8001813f9bd485bd5aa421e6f5216f56a9087ac34c57d15aa421e6abd213f3300fbe5318d443eb80006223e681114f17690af9a04453ccde9c8c43cd02229e6e5314f37298a78601f9ae4d7a6bf35c000c887c300fcbf8b6de5fd5b000644be50d217f52880b79c34c57cdea42de1807ffbdfdefcfff78003221f46a9087a994c47ccd44400003edff7f3fefc00198a799980191f8f727cdc930003111f = true := by decide +kernel
  have h15 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,30),(2,38)] 0 54 57 0xb14853c315f34a88a78b54843d5ca629eae5314f37690afabb4857cdea42de50d217f28690bf8601fee8ffdb1bfbc0000c093ca1a42fe50d217f0c03fdcfffb5f7f780001812793b4857c55a423e2ad211f57a9887a200080997f2de79d00003111f16290a79b94c53c300edfafff9f5c0000006241e2bd213f0c03efcef7d795c00000189078b54843c85003ffafffb5f7fd0000198bfabb4857c5da42be1807ff97fdefefff00003221f0c03bfedf7f777fbc00018137ac34c57ca1a62bead5210f0c03fa68c777f4f1800019137ab54843c9aa421e4ed215f28690bf9c3405fd61a62be1803ffda7feb4fff00003024f56a90879bd485bc300fefa7bfdedfcf0000644de1805dfcfffebafdf80003026f1569807b7dff5ef4fff80003226f0c0130098044026000001910fa2954c4fd15aa421eac5214f52a989f98ac4c5bccc0107814024004200001888f8b14853cdea42deb0d315f37298a78c34c57cdda42beaed215f57690afab94c53ca1a42fe50d217f28698af8c34c57ca1a42fe70d315f18698afabb4857d61a62bead5210f456a9087a180080897f2de79d80003111f = true := by decide +kernel
  have h16 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,30),(2,38)] 0 57 61 0xdea42deb0d315f0c0325fd0e63f200000018907842de10af8629eb0d315f11665e017f56a90879394c53d59a02dead5210f27298a79394c53c4602f884fc3007e3fbfddfc7e00000644de8af5216f56e989f9804d168ff0dc49000003111f17298a7862be2d5210f0c03eafbc577f5c0000018937842be10af842be4e5314f0857c215f0857d5aa421e90d315f16290a7a180191faf727cdc800003111f58698af943485fcdea42de50d217f28698afabb4857c300fcd7e6bd35f9800006443e1b62f01379434c57d5aa421e4e5314f230809f9bd485bd5aa421e4e5314f56a9087ab54843d5ea42de8801f78a631a887d00000c447c314f57690af9c34c57c200fdef317df9f800000604de70d315f52698a7943485fce1a62be70d315f28690bf9354843c89a629eb0d315f38698af9134c53d49a629e70d315f3356a9087a2220064f028f6b48a400003111f = true := by decide +kernel
  have h17 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,30),(2,38)] 0 61 65 0x2ed215f57298a7ac34c57c57a427e2bd213f16a9087aa3404fc011f28698af9444053c013f274809f939404fd61a62beb0d315f00b31b0be4ede0000006223e10075c4fffeea80000003026f57a90b78421e485014f16a908793c4053c5aa421e2d5210f57690afabd485bc200db876dc1b4e0000006047e2d5210f300e9fe77e0e470000006223e70d315f57298a78b54843ca1a42fe2ed215f38698af8601fb7dffebbbf000000c093c90a029ea71010f53080879354843c9ca629e50d315f58698afa0c05f109f8b54843ce1a62beaf5216f16a9087ab74c4fccc03a590e7a1428000001888f8c34c57ca1a42feb0d315f085bd1da42be50d315f085bc216f58698af8ac405bc56202de10b7abb4857d61a62be2b5016f085bc370ae221f56e989f80386187e27ebc000003111f = true := by decide +kernel
  have h18 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,30),(2,38)] 0 65 77 0x58a429e2c5214f17298a78b14853c54a027e4ed215f004fd61a62be108789394c53ca12029e4c5214f576809f802de50d217f16a90878b54843c58a429e0093a0e392e00000000c447c5aa421e2ed215f0c02cdfffbb79000000018137862be18af862be009f8bb4857c010f0c0266bc14c57000000018107889414053c315f0c001eb328356400000018107842fe18af842fe18af862be0113a0e392e00000000c447c5ca629eaed215f16a9087abd4c032283d6650600000019107842de50d217f57a90b78601b9afcd7a6b0000000c887c5aa421e1806e6bb35e9ac0000003221f0c037efeffd7d600000018127802de511014f27a90b793f4053c444037fffe9b7f6000000198b79394c53ca1a42feaed215f00121b0b68dd80000006223eb0d315f17298a78b54843d5ea42deb0d315f16a90878a04043c93a023e511014f1280809f9434c57c9ca629e2a1017f27298a78b54843ca1a62beb0d315f17298a798000fdb006cea0000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,30),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h10) (Cheap.HC.of h11)) (Cheap.HC.app (Cheap.HC.of h12) (Cheap.HC.of h13))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h14) (Cheap.HC.of h15)) (Cheap.HC.app (Cheap.HC.of h16) (Cheap.HC.app (Cheap.HC.of h17) (Cheap.HC.of h18)))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,30),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed30 : checkOwnerSeed 39 30 = true :=
  Free.cover_seed r39 (by decide) top30

set_option maxHeartbeats 0 in
abbrev top31 : Free.Cover 39 (Cert.seedSt 39 31) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,31),(2,38)] 0 0 10 0x3341c909f860000000edbf7ffbfdd8c887cd01242be601216f20090b78000000166fdffb8f7ff111f30843cc210f300000003ddfbbf7f67fe223e821210f34109087a084843c50400000007f7e3fff5eff909f90c4853cc81242be6239213f00000001c5d97f5febee223e6281300000000dde3eff5bd8604de6239213f110908790e484fc942027e8ad010f24a80a7900485bc300000000f9bbfdddfcee447e239213f5509000000006af57dffd6ef026f30090b788e484fcc0242de000000013277e6b381fc447ccd092423e425014f21c909fa01405fc492423e0000000033f6eeffddfc447cc472427e239213f513c42017f30490af90c4853c44d0e884fc210f11890a78400000000002050a1428c08bc0000000075efddb79d5888f8021e2601216f0843c472427e231214f000000001dfbdf7fe59e223e821210f11890a788c4853cc0242de23d016f0857c862429e401216f11c909f84000000001b678fb7c79c08fc0000000015c4f5febf7888f8884843c462429e231214f20c809f90c4853c481242be231214f124908f80000000007d7cbff377111f085bc472427e23d016f085bc20000000001f9cfdbaff604de10b78000000000dcffbfd7bb111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,31),(2,38)] 0 10 19 0x86661ac0b110f8400001f77fbf5feaffffc09bcc0242de6615211f000006fe5dfbff57efde223e6666601216f0800001ffb77afffb6ff78137840000054a9122548952ac08bc2000003870c183860e1c6045e601216f0c00001ddff6effd37ffb911f980485bcc42421e691114f000006ff95c3f96faf7e223e61800001efe6f5ffdbefc3226f20490af9024857c81242be6000005ffbbf5fcefdffc447cd04a62be6601216f30490af99824857c80242de601216f31890a788e484fc000003ef77ecfc6fadf888f999824857d182427e421210f56490a7a30484fcc42421e631214f000000fddd7bdf7d4dfe223e66409215f20090b7a30484fd102429e09215f0000007dddfbff3ceffe223e6688c074427e68c9214f26490a7a084843c992429e401216f20490af980485bcd072427e621210f0000003e54d1fe7f2b7e223e6601216f21890a790c4853c80242de401216f0c0000007f77eedfeeffd9137980485bcc42421e0000003fbb97f2f55ffc447c462429e601216f21890a790c4853d1180e884fc81242be401216f30490af80000007eefcdcafe7ff111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,31),(2,38)] 0 19 26 0x110d5e242be4f9216f27890af91bc0510af86c074447e180001fbe9eed773d3fdb226f31890a7840000000f7bc75ffedf9c49bcc32229e000fd9fe3b73deff5efc447d55c938c53d5e242be18001fffaeefd7bfebfc3223f0d80e888fc200021850c0821430a186243e609215f40490af9884843d182427e8c9214f31090878001ff7ee6fdebb8b7ff111f56c90879840003f3fd7a77a7cff5fc093cc0242de401216f20090b7900485bcc42421e8c1213f510908788c4853cc0242de0003fdffbaf77652dbfc447d0d0cd51e028857cc0242de601216f30090b7980485bc81242be621210f31890a7980485bc216f0000debddd937d3fef36223e88c9214f33330490af86d844441e8c9214f080000006af747fabed5f890f98c4853cc42421e609114f00007ebcddfbde7f0ff6223e666601216f30090b79824857c2000000074dfbff3e8ffe24de649211f00003ebfddbbfd3feefe223e6661b61111078600001ffff9f3be7ffbec89bd01242be601114f0843cc02229e08a780000f7d6efdff97f3eb111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,31),(2,38)] 0 26 30 0x16490a78b64843c592429e2c9214f57c90b7abc4857cd062429e4f1215f54780a215f44603a213f0c00006fff77eaddfeffd9137a024857c80242de401200000006bcdafbdd6db624de108788c4853c20000000001b87de3ef16243e00c769bfbaf5eedbcfac447d115f242dead9210f27c90b79a13c0510af9024857cc42421e10879894453cc4a229e006ffde6bbf6beffcbbc447d5ba627e10b7abe485bd5b2421e8ad9210f56c908786d844441e1b611110791b21910a78400377afefbe675fdffdc09bc36c22220f5530004000200010000800660017ffebfbf47ffafffc88fd5180e884fc80242de601216f097088493c00533aff55c4f5febff888fab74c4fd0215f56c9087a206001e9df4eba73d38000c887d0200004081000008102006045e18002ffefe6f5efdfefc3226f08000f2cb5318e196a733893786f01444be409215f20090b79980485bcc62429e649211f31090878001b875eefde5aff13f111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,31),(2,38)] 0 30 34 0xb64843c5b2421e2d9210f0c06c7dffff58f800000191379be485bd5f242de10879bc4857d5b2421e511217f28890bf9bc4857ca2242fe61be0111379999b24853cc060fd3dc73aaf5ddbff888f8b64843c301f699bed133c0000006049e10b7944485fc372b2221f56c9087944485fc301ffefef7df3ffdfc006443e511217f0db088883c9f242de1805f72fb92d8bee5f723221f0802952a54a142a54a95381178601d3fce9fa60ff3a7f9c80018060c0306018300d899f84003bce5779c2ef395dec093ccc81242be66666239213f01e59e6ec5d17e572f6e223e18af9434c57c592429eac9214f57890afabc4857c9f242de46c864429e511217f48890bf86d844441ea4c074427e100000005a000d0016803023f331890a799805bdf7f8cccbbbfd7bb111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,31),(2,38)] 0 34 37 0xc0777f3dff5ee000000191378b64843ca2242fe511217f28890bf9944485fd5b2421e61be011137944485fcc36c22220f546c22210f320490af9900485bc81242be839213f01d7cabbdd706d6eebfe223e8f1215f37c90b79be485bc9e242be180fff77fbeddffee0003221f28890bf8602f95fd7b972bfaffb0c89bd5f242dea4c864429ea4f01442be6a4f01442bea8c074427e409215f20090b79900485bcc42421e036f75ff2b7362bf1ffc447d5b2421e1b959110fabe485bc382c2223f46c90878b64843c210f0c07b7f37ee76fe6f0001893793e485bc9f242de4f1215f27c90b793c4857c301edfcdf99dbf9bf778624de180feedffe6eddbffdfe3226f28890bf99a024857cc0242de401216f331890a799980e93a29666ddfb8b0ff111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,31),(2,38)] 0 37 40 0x37c90b79bc4857cdf242de2d9210f37c90b7840142050a10205000000c48bc301fdd3ffd9fbb7e0000644de6f1215f0c07f7f3dfe7efe7b00019137944485fca2242fe8f1215f28890bf93e485bc3780a225f34780a215f0db088883cccd92429e88c074427e221210f34109087980c39a78acbdefbca2eb111f085fcde242be2d9210f328890bf9be485bc3015b7cd7bcb2fbac000624de511217f28890bf93e485bc9e242be180adbeebce597dd7be83126f0c07f5fdfed3ebfbfdff991378403ae7d73e9975cfae7dc087c36c22220f346432214f3320090b79024857c80242de66839213f11090879998093cf1f2a68ee3fc5a3111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,31),(2,38)] 0 40 44 0x2d9210f308039fdcfee7e73f80001890f84f8c4249e511217f28890bf9bc4857c36c22220f0c07ffbffc77efff7ff81910fabe485bd5f242de6684d844421e6603cfede43b56beefde0c447cdb2421e2d9210f32e88a79be485bd5f242de511217f37890af9be485bc301fddbffdddbb7ffbf8644de68d844421e65143c600b9df7fb963befff20c89bccc3603a223f33080000020400002040801811799a084843c3000000001dfbb7ffbf0644de02ed7dfb2b86e0ff1e0c447cde2229e6f1114f36c90879bc4453cdb2421e6f1215f37c90b79bc4857cdf242deaf1215f0c0000ff9fb7cffde7ff1911f99990c4853c300000003edfb7fd7efc644de6602e8fdfb9af7de9d5b0c447c5e242be180f2fffe38edf0000003226f37c90b78603d76d7faad6ff58000c483ca2242fe180fff7fdbafdffeff803221f0c07da4bfb416f692fec18127944485fca2242fe6f9216f0de028897cd41242be666831214f11c909f80dbef5de2fc9f8fe5b3111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,31),(2,38)] 0 44 48 0xe12229e10bf8b64843cdb2421e711217f36c9087993c4857cdf242de4d9210f28890bf9c4485fd1e242be6f9216f0c07ffbfedf7cfff7fc01910f9c4485fd5b2421e6180007ff8fefd7efeb803223f333330074deb9cd11752fa006223e2c9214f085fccda229e2d9210f37c90b79b64843ca2242fe511217f28890bf86d844441e6f1215f38890bf99094c57ccccc018fd97735eff997a01888f8603eff5f9f3f7c000000c49bcde242be6d9210f37c90b78203ff75cdbb97fbae780c09fca2242fe6f1215f3308000002000000204080181179988c4853c07dbfafb36edf47fb01888f9bf4453cdfa229e6e5211f36c90879b64843ca2242fe511217f28890bf93c4857c9e242be1b61111079be485bc3603a223f333341c909f99807b7b252eddff94f203111f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,31),(2,38)] 0 48 52 0x1a04453c301f5efbfbdebc000000624de511217f56c9087944485fc201ff7dbbfdfafbf7000604de180fffd9feefdfb7f8003026f37890af9be485bcccccccc075f7aaf676bac78001888f9be485bca2a229e711217f38a90a79454853ca2242fe511217f28a90a79bc4857cde242be6f1215f47890af9c4485fce1a62be6180001feebeedffbd4003226f00f6ec1f1db1fd7f8006223ead9210f16c9087abe485bce2242fe711217f28890bf9c4485fc30174eecfece9dfbc000644de4d9210f0c07ffbfbd77efff7f001910f8403f2bfde53f7caff800c093cdf242de18007f7f7befdefefe003221f333333301c374edcdebdb514006223e6f9216f37890af9c1484fce0a427e1087ab64843ca2242fe511217f0c07f7f3df77efe7bf80191379bc4857cdf242de666666109f980d9fa71eebdd784b003111f = true := by decide +kernel
  have h11 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,31),(2,38)] 0 52 56 0x5b2421e6f9216f16c90879be485bc301ffeaff7dfbffd00006443e6f1215f57890af93e485bc9e242be711217f37c90b7ab64843d1002deebfc666dddc0001888fabe485bc862b28853c210f0843c372b2221f28890bf9be485bc210f0843ca0a427e511217f28890bf8421e1087a3c4857d0c070e934e75efdda0001888f9a24453ca2242fe505213f27c90b793e485bccdf242deb0d315f57c90b79980fbfe79aedcef9e0003111f34288a78b64843c216f37c90b78603dfbeefdbf7ef00000c88fc562423ead9210f37890af9364843ca2242fead9210f37c90b79be485bce1a62be18015ffbafefd3ffe0003223f451e98879807a671fe2b89ebf0003111f = true := by decide +kernel
  have h12 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,31),(2,38)] 0 56 59 0xb64843c5b2421e2d9210f0dcac8887cdf242de6f9216f0843d5e242be505213f15c80bf944485fd5e242be6f9216f356c90879a00c1ea7b8e7d5e800003111f16c90878603ed137da2678000000c093c216f158908f8ac4847d5b2421e511217f158908f944485fc562423e4f9216f0c02fb97dc96e5f700001910f84014a952a50a15280000c08bc3007ceffffcf9dfc0000644de86603cb1cdd8bb2fc80000c447cde242be695114f37890af8bd4c079adfdf75af800000189078603f2eefd63f5e000000c89bc301fdf7fef1fbf800000644de511217f57890af8603ff697ff3f6f2c0000c09bcde242be511217f0803d78f5eb56af580001811793c4857ce2202feaf1215f55e80b79be485bcdf242de6f1215f37c90b7ab64843d15ea621eaf9216f415698b78028f8306c3563300003111f = true := by decide +kernel
  have h13 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,31),(2,38)] 0 59 64 0x603e3b7ffbbf74000000c89bcd4ea027e511217f301f3fefdddfbb0000006223e10bf8bc4857c216f328890bf842de491201fd4effa57bd0000006047e10b7842de10b7802de1bb33011f8603fafeff6bf5f000000c89bc5b2421e705201edef7ffddbd800000604dead9210f16490a798092cf1f2a68ec000003111f17890af944485fd5f242de511217f36c90879174053d5f242deaf9216f56c9087ab64843d10310f01f6ceefd1f868000006223e10af9be485bc215f0857ca2a601feddfbdbf7b800000c09bc215f0dd99808fcdf242deae5314f0857cd15ca629e036e75ff2bf36000000c447d5b2421e100a11d28e84540000003121f37c90b786e564443e8d9210f37c90b78421e100ffdf7faefdfe800003026f27c90b79454853d4ca021e4f9216f26c9087a99404fc27456027f37c90b7a00e91a29667ddf800003111f = true := by decide +kernel
  have h14 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,31),(2,38)] 0 64 77 0x20056dab6d5b000000006043e1007d4fea7e5000000003021f16490a7888029e2509014f27c809f8bb404fc592429e01edec95bb700000000c447c5b2421e6495014f248809f842fe10bf8021e4fd014f005fc2017eb7ffd4fa00000006049e10bf842fe02cfede43b540000000c447c5e242be2d9210f57c90b7abe485bc922027e511217f47890af9abe485bc372b2221f16c9087ac54c0073befff2c400000019137809b5f7ecae180000003111f17890af8b64843d5b2421eaf9216f17890af8403bffcfffb970000000c093c9f242dead9210f128890bf93d4053d5f242de02ac7d2dbb770000000c447ca2242fe180f2fffe38ede0000003226f57c90b7a9e4043ca2242fe2c1016f576809f8b0484fc592429e8af1215f01a7debbcdf900000006223eaf9216f37c90b7abe485bd5f242de100fbdfeffef5b0000003026f0c07d74fff77ee80000019137abc4857c912029e2479013f16c90879394047d5da027e2d9210f160909f80c39a78aebde0000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,31),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)) (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.app (Cheap.HC.of h9) (Cheap.HC.of h10))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h11) (Cheap.HC.of h12)) (Cheap.HC.app (Cheap.HC.of h13) (Cheap.HC.of h14))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,31),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed31 : checkOwnerSeed 39 31 = true :=
  Free.cover_seed r39 (by decide) top31

set_option maxHeartbeats 0 in
abbrev top32 : Free.Cover 39 (Cert.seedSt 39 32) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,32),(2,38)] 0 0 12 0xd04a421e6835214f30690af9094843ccd04a421e0000003e4bebedff2ffc447cd07a427e6825210f208809f8427e605216f30290b780000001dcfbff7de9ff111f30843c210f0843c86a429e43d213f0c00000017e7dfbf7ebdf91178421e1087840000000e59efebfc9bfc09bc0000000e67dfbb2f3ff888f9990d4853d162021e8ad010f20290b784000000031245beb624ac49bcc1a42be000000057aeffcfba7fc447c46a429e80d215f41a90a79084053c86a429e411013f24a80a79244053c47a427e405216f20690af90d4853c200000001cd76ffff9afe04de1087842be0000000371ef5d8c177c447cd09a423e84d211f126908f88f484fc86a429e411013f20290b78023e6235214f085bc00000000f45fd8ff73b888f88d4853c46a429e235214f208809f988d4853c00000000e6dffbff7bd888f88f484fc47a427e425210f20690af898405fc47a427e225210f0000000038f7eeef9f7e223e10afa0d4853c4215f126908f800000000ebbfb7feedf111f412908788f484fc491a029e235214f126908f8000000006dbfb7beeef111f11a90a7842de10b7906404fc812029e10b7842de225210f126908f8000000002b3bd7eaef7111f11e909f8894843c822027e491014f21a90a780000000007bfb77effb111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,32),(2,38)] 0 12 20 0x15ba421e6661b11f111f9834857cc0a42de60d215f30d88f888fcc1a42be605216f30290b79864847c000071eee3defa7e6df888fab34853cccc0a42de605216f330290b7a034857cc0a42de00001bff6bebbc3fbffc447d5ba421e8dd210f3354623e213f0c00001ff717dfffaf3e19137981485bd01a42be80d215f20690af9981485bcd22229e10b7800002bcccd9df77efb7111f3334129087986000007fbcbefffe79fcc89bc2000003f7bc76f7c7defe049e825210f30290b79834857c80a42de40d215f30e980000007def997fbadf3226f4129087800000ef4ab8ef5bebff111f33350690afa31484fccc213f312908780000077d6fbdf7de7fb111f3308000003f5c7dae7f573f811f9094843c84a421e60d215f080000037ff54ffea5ffd8127981485bc44a421e885114f11a90a78894843c000003f6f7debb367f1888f9a334853cc0a42de8cd214f46690a7a334853c4b2400000019dbe779f1bfec09bc214f0000007fbdf75ebcdbfe223e66180000016dedb7fedbf83223f320290b79094843cc0a42de40d215f311a90a78000001b9afbbf3f27ff111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,32),(2,38)] 0 20 27 0x2bd4c43c56a423e8afd216f3537a0e215f08003fe57ff48f7f95fff8127840001c3870a0c3870e1cc08bc36e26220f0db898883cc0a42de605216f335a1e114f30e88a7842de001bbaff7aceb5fabbdc447d15ba421e84fd216f080004c826411209904c9890f981485bcc0a42de1000001decef277b3bd9f121f31a90a78003d6ffde7bf377efff111f16690a7a199993d4857c20002ef7ddde7b3bdf776049e605216f536636214f0800008dffd7d91bffaff893798d4853c20000000ff5f6d7ffcbfe24de0003f9cb7bef49ff3ffc447d109ea42be618000fcf7defbf9efff83226f30290b7981485bc81a42be625210f312908798d4853c0007f7b8f7d5ebfd5ff888f99860001fff57b6ffbebfe0c89bd01a42be605216f30290b7981485bcc0a42de605216f31a90a788f484fc0002f7feb3cbf3bf7f7888fab1484fd5ba627e81b11f111f99981485bd5198d8853cc0a42de60d215f30690af981485bcc7a427e0000abfe3badbd7abffc447cccd12a427e0d215f30690afaa311f109f981485bcc4a421e605216f30290b780001e7fdef3ff29edff111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,32),(2,38)] 0 27 31 0x356e90878421eb0d315f28698af89c31318af8601f7f3df7bebe7bffe0c89bc900a62bef41c42bea2f41c42be1b7131107988d4853c03bf67b6e6d7fbff7fd888f8b34853c59a429e2cd214f0857c59a429eadd210f0843c3007b7dd7fdf6ffa8000644de1801a3468d0a3468d1a03222f246636214f0df81889bc36e26220f20690af86000003f7c9cde79fbe6c09fcc4a421e625210f006269ffb8f6eeef9ffe223eaf5310f57a9887a2bd4857d5fa42de86dc4c421e18001bf7efcfbb3efdfbf222f0c0001bdffe19d7bffd3391379894843cc4a229e005ffbde7aeeedffbbfc447d15ea621eac5213f441a90a786dc4c441eafd216f0d88f888fd4988f884fc2000028e945423a51d28e243e635214f0843cc4a421e10af8007cedfd2fb9f7fe3df111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,32),(2,38)] 0 31 34 0x10bf8bf4c0fa9fb5df79300000019137945485fca2a42fe515217f27e90b793d4857ca2a42fea8f41c42be515217f30800017deff296fbdfe5789379034857cc80a42de080000007a6b3fcdf4f7f026f30690af8177fabf4ea3ef1eedff111f085fcc216f16e90878b34853c4d9158c03fa776d57c3fb60001912f86031ffe8ffbc7ffe0000c88fc9fa42de515217f27a90af8603ffbffd7be7ff7ffa0c887d0de838857c36e26220f080027cacac10e565609f812fac5485fcd0988f884fcc81a42be405216f08000004081000408102181179998934847c46a429e10b78074beae9e81ba1eae77111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,32),(2,38)] 0 34 37 0x16e908786e96c443e2dd210f56e9087945485fca2a42fe4f5215f0c0f7fffbef5dfffeffc1911f9bf485bc303ffdffef577ffbffde6443e515217f28a90bfaa3d0710af986dc4c441e6666825210f333036f7d5f2135b47fd74e223e6fd216f080fbbdafed657000000181378b74843cc9fa42de181fd7f7dbedafeff7803226f28a90bf86dc4c441e666640d215f462909f9034857ccc0a42de605216f303a7fdf3b9b5c6fbc1fe223e2f5215f0dd2d8887cdfa42de181e77ef7be6bc0000003223f16e9087ab74843cdea42be4fd216f0c0fefffe7975fffef001913786dc4c441e1b71311079bf485bd51b898843ca2a42fea4c47c427e61b11f111f8600001dfbf3afdfbf7efc88bc81a42be405216f080000003cb35fd7f977f8137998053fe5dc86bf365e9ff111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,32),(2,38)] 0 37 41 0xc0faedffed7dd00000019137945485fc5ba421e515217f0843cdea42be6f5215f56e90879bd4857c37a0e225f28a90bf9937131087999981f7e077d0fbdf7be7f3111f16e90878b1484fc5ba421e515217f28a90bf945485fc384c6223f28a90bf945485fca2a42fe181ffeffe7cfbffdffc03221f27e90b798b21b180097bacfcebcbdd67fb227f52623e213f0db898883cc998d8853c3000006fdf9f7efcfbf76445e6405216f112908788d4853c46a429e039f89cb73ef5d8f3f8c447cdfa42de2dd210f37a90afab74843c5ba421e6fd216f37e90b78421e181ffeeff7e7bffdc0003221f56e9087abd4857ca2a42fe4fd216f0c0febfbfcf3d7f7fbfc19137945485fcd1e838857d22a42fe68f41c42be61b7131107901485bd19a429e40d215f350290b798187e0d71a33bb7b6afb111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,32),(2,38)] 0 41 44 0x6f9114f37c88a79bd4857c216f36e908786047fe3ff1be8ffc0000c487ca2a42fe715217f37e90b7abf485bcd5fa42de666606c6fbbe6beabc7fbe0c447c5ba421e6f5114f37a88a79bd4453c303fa7eff5df5fc00000644de6dd210f37e90b79945485fca2a42fe6fd216f37e90b7993d4857cccdea42be180007f7faefafeff7fc3226f54623e213f3341e909f9998076965cce7bd46fc583111f085fc5ba421e2dd210f085bcdba421e6fd216f2184c6213f36e9087945485fca2a42fe6f5215f27e90b786dc4c441e6f5215f0c0feffff797dfffef3f191379bf485bc303fafeff6d75fdfeffc644de1b71311079bf485bcd1e838857cc81a42be66180000003a65b9ee74ea3026f412908781359a2f4238ef57abe3111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,32),(2,38)] 0 44 48 0x5ba421e6dd210f085bc303dbfdf8e5b7fff0000644de6fd216f0c0fff7feaf7dffeffc01910fa3d4857c303bf7ef9f9e7efdfb006445e10003c7f878fb0f1fe003024f333333302ebfdf9bda73add9006223e66d114f085bcdba421e6dd210f35a908f8407efedf37bcffbc0000c49bcca2a42fe515217f080b162c50b142c58b0018117945485fcdea42be6fd216f30db898883cdfa42de66666825210f03e995f81dd4dcbd5806223e715217f16e908799a4453cdfa42de6fd216f36e9087945485fccdea42be66a4d211f311290879999981d3fc7b5ef3ef68c803111f37e88a786065fdffe78ef8000000c49bcdfa229e10af9b74843c210f0c0cffb7fcf1df7fe000189379bd4857c9ea42be6fd216f0c0fffefc437dfdf8c7818137abd4857c303fb7fd77cf6ffaffe0644de6f5215f330c00003bf5e7dfbf7ef819117999999980f3743d9c7bdb69c403111f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,32),(2,38)] 0 48 53 0x685114f36e9087842de2dd210f15a908f87098c447e66fd216f338a90bfabf485bcdfa42de6666607972afd4be4fc7c000c447c217f38c88a78b74843ca32229e2b5211f37e90b79464853cc9ba421eadd210f38a90bf9bf485bd1106a429e86604dbba7f3a8eb5ba000c447cd9a429e2f5215f36e9087abd4857c5ba421eadd210f28a90bf945485fca2a42fe181b9f7efde73efffc003226f0c0feedf7ef3ddbffc0019137999a00f3d663de7afb77c003111f38888a79bf485bc5ba421e6dd210f37e90b79c5485fcdea42be515217f37e90b7945485fcdfa42de4dd210f37e90b79c5485fd0dfa42de88666035be94363ef59e7000c447d1ea42be6fd216f154981bafe2bee71fe540003126f28a90bf945485fd5ea42be4dd210f37e90b78607ffbfed7befff7fc00c887ce2a42fe6fd216f37e90b799981b7fea31ebabf7fa003111f = true := by decide +kernel
  have h11 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,32),(2,38)] 0 53 57 0x217f3085bc5ba421e2dd210f146456302fe95db55f4fec0000644be181c7fba3fef1fff00003223f27e90b7945485fc9ba421e44f8c4607fbe7ff7aefefc0000c093d5ba421eafd216f56e90879c5485fd15ba421e666ae5314f02e9755d3d0774200006223e108798421e10158c8ab181163200003024f0843c86131884fd49202fe10879bf485bd5ea42be8075fb3db636ffde0000c447c5ba421eafd216f37e90b78401404a4252028000000c487c215f36e9087945485fc5ba421e1087945485fce2a42fe2d1017f080fef63fde55fbda00018127abf485bd5ba421e68acc9c629e074493db71efddd0000c447c5ba421e6fd216f0c0b6ff1b7f6dbff60001911f945485fcdea42be515217f37a90af9bf485bcdfa42de6fd216f56690a79a01f6fe571eabfa7e0003111f = true := by decide +kernel
  have h12 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,32),(2,38)] 0 57 61 0x6fd216f0c0d1dfeaff7570000001911f8b74843cd4ca021e101ffbffdde5bff000003027f58480878b74843ccccc0e9df7cee7d71800001888f8a84453c542229e6fd216f0c0f3af7bdf3de0000001911f8b74843c5ba421e8f5215f27e90b79c5405bca12021ea65013f28a90bfab74843ce2a42feaf5310f356e989f8053de5dc87bf3000003111f085fc303ea5ed77df4c000000644de2b5211f28a90bf945485fc211f26e90879374843d5ea42be6fd216f30c00017af7e79bda00001813f98177eabf4eabef000003111f0c07773ffbf6c0000000189379bf485bc303bf4ffffc9700000006241e2c5213f0c0e8ebffd955f000000189078b74843c215f28a90bf8b74843c303ebebbdc5d7ff40000644de181fbb4cfc6f379800003026f0c0febbbfdf7d7f700001913787098c447e515217f26e90878607f9dfcffa6ff380000c087c5ba421e2dd210f26e9087945485fc95e1a804fc5ba421e181fdd3ffdcfbb7e00003226f16e90879bf485bc5ba421e61800fe7f7f2fbd9e00003223f4356e9087a180836040182b93000003111f = true := by decide +kernel
  have h13 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,32),(2,38)] 0 61 66 0xb74843c5ba421e2dd210f0843c5ea42be4fd216f16e9087ac24043c9ea42be2f5215f162909f81f7e077d4fbc0000003111f16e90878b1484fc5ba421e2dd210f28a90bf945485fc203f6f9ffd9f7e000000604fe515217f28a90bf945485fc202f5b7edbd65e0000006043e4f9014f401c7c4e5bdf7a0000006223e2dd210f145c7620123ca99e544c0000006247e2f5215f085bd463338853c216f16e9087842de2b0cf402fe515217f356e9087842de06c5aaff6beaa000000c447c5ba421e2c5213f56e9087945485fca2a42feafd216f38c90a79444043c9fa42de44f0d4027eafd216f57e90b7abf485bcc0e37c6f8d55fc000001888f842be1009534a9a44920000003121f0857c5ba421e515217f0857c215f26e90878b74843c201deeeff75f3bc000006043e2dd210f16e9087842be6188781b73eaf90dada000003111f = true := by decide +kernel
  have h14 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,32),(2,38)] 0 66 77 0xa2a42fe2dd210f16e90878021e4cd214f11316690a780d3fc7bdef000000003111f16690a78605ddfb7bfba80000000c09bc217f085fc217f0843c302fffcdffd9000000006049e2f5215f127e90b793e4053c5ea42be1817dbfebfe7a00000003226f00e6e87bb8f400000006223e181b7fffff66b00000003026f17a90af842de515217f117cb6017f16c80bf8b74843c9f2029eafd216f57e90b781b1beef9afa00000003111f57e90b78a881cdfffffe9b80000003016f57e90b78b74843c5ba421eadd210f284809f8b74843ca0a029e4f1013f16a80bf8bf485bd5fa42de2dd210f03a87de998e700000006223e10bf8b74843c58a427e10b78b74843d5fa42de2c5213f16e90878b74843d4ea021e4c5213f28080a78b74843c5ba421e2dd210f0c0f6ffff797de000000191378b1484fc58a427e2dd210f162909f81259a2f4238c0000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,32),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)) (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.app (Cheap.HC.of h9) (Cheap.HC.of h10))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h11) (Cheap.HC.of h12)) (Cheap.HC.app (Cheap.HC.of h13) (Cheap.HC.of h14))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,32),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed32 : checkOwnerSeed 39 32 = true :=
  Free.cover_seed r39 (by decide) top32


end A325480Modular

end

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H4_R1.H1 := by
  intro i hi hx
  interval_cases i
  · exact A325480Modular.seed0
  · exact A325480Modular.seed1
  · exact A325480Modular.seed2
  · exact A325480Modular.seed3
  · exact A325480Modular.seed4
  · exact A325480Modular.seed5
  · exact A325480Modular.seed6
  · exact A325480Modular.seed7
  · exact A325480Modular.seed8
  · exact A325480Modular.seed9
  · exact A325480Modular.seed10
  · exact A325480Modular.seed11
  · exact False.elim (hx rfl)
  · exact A325480Modular.seed13
  · exact A325480Modular.seed14
  · exact A325480Modular.seed15
  · exact A325480Modular.seed16
  · exact A325480Modular.seed17
  · exact A325480Modular.seed18
  · exact A325480Modular.seed19
  · exact A325480Modular.seed20
  · exact A325480Modular.seed21
  · exact A325480Modular.seed22
  · exact A325480Modular.seed23
  · exact A325480Modular.seed24
  · exact A325480Modular.seed25
  · exact A325480Modular.seed26
  · exact A325480Modular.seed27
  · exact A325480Modular.seed28
  · exact A325480Modular.seed29
  · exact A325480Modular.seed30
  · exact A325480Modular.seed31
  · exact A325480Modular.seed32
