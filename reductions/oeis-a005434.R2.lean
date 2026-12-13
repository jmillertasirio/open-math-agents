import OMAStatements.S_oeis_a005434

-- Reduction oeis-a005434.R2 of A005434 by @jmillertasirio

/-!
# Counting binary period sets with prescribed borders

For OEIS A005434, a border of length b means equality of the prefix and suffix of length b.
Both the empty border and the whole word are included. For each n and
each set B of required border lengths, count the distinct border sets
of words of length n that contain B.

There are two recursive operations.

* A required overlap of length at least half the word contracts the word
  while preserving its short borders. Its period determines the extra
  long borders uniquely.
* When all the requirements are short, group by the longest proper border.
  In the overlapping range, Möbius inversion isolates the least period.

For a short proper border we use constant padding. If both padding bits
gave an earlier period, shifting once by each period would force the word padded
with ones to have a zero where the word padded with zeros has a one.

References include Guibas and Odlyzko, Periods in Strings (1981), and
the long-period count in the first reduction by @Brean0. The problem
statement and encoding are by @Dugongue.
-/

namespace OMA.MarkedBorders

open OMA.S_oeis_a005434 Finset

/-- A shorter period on either side of a constant gap forces one
    which is at most the length of the given prefix. -/
private theorem shorten_pad {m p : ℕ} (hm : 0 < m)
    (u : ℕ → Bool) (c : Bool)
    (bad : ∃ q : ℕ, 0 < q ∧ q < p ∧ ∀ j : ℕ, j + q < p+m →
      (if j%p < m then u (j%p) else c) =
      (if (j+q)%p < m then u ((j+q)%p) else c)) :
    ∃ q : ℕ, 0 < q ∧ q ≤ m ∧ ∀ j : ℕ, j+q < p+m →
      (if j%p < m then u (j%p) else c) =
      (if (j+q)%p < m then u ((j+q)%p) else c) := by
  let w (j : ℕ) := if j%p < m then u (j%p) else c
  obtain ⟨q,hq,hqp,h⟩ := bad
  change ∀ j, j+q < p+m → w j = w (j+q) at h
  by_cases hsm : q ≤ m
  · exact ⟨q,hq,hsm,h⟩
  have all (j : ℕ) : w j = c := by
    have head (i : ℕ) (hi : i < m) : w i = c := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        rw [h i (by omega)]
        by_cases e : i+q < p
        · simp [w, Nat.mod_eq_of_lt e, show ¬ i+q < m by omega]
        · let t := i+q-p
          rw [show i+q=t+p by dsimp [t]; omega]
          simpa [w] using ih t (by dsimp [t]; omega) (by dsimp [t]; omega)
    by_cases hj : j%p < m
    · simpa [w] using head _ hj
    · simp [w,hj]
  exact ⟨1,by omega,hm,fun j _ => (all j).trans (all _).symm⟩

/-- Any prefix of length m can reappear after p > m shifts without a
    positive period smaller than p. -/
theorem pad {m p : ℕ} (hp : m < p) (u : ℕ → Bool) :
    ∃ w : ℕ → Bool, (∀ j, j < m → w j = u j) ∧
      (∀ j, j+p < p+m → w j = w (j+p)) ∧
      ∀ q, 0 < q → q < p → ¬ (∀ j, j+q < p+m → w j = w (j+q)) := by
  by_cases hm : m = 0
  · subst m
    refine ⟨fun j => decide (j=0), by simp, by simp, ?_⟩
    intro q hq hqp h
    simpa [hq.ne'] using h 0 (by omega)
  let w (c : Bool) (i : ℕ) := if i%p < m then u (i%p) else c
  have firstPart (c) (j : ℕ) (hj : j < m) : w c j = u j := by
    simp [w, Nat.mod_eq_of_lt (hj.trans hp),hj]
  have shift (c) (j : ℕ) : w c (j+p) = w c j := by simp [w]
  have agrees (j : ℕ) (hj : j < m) : w false j = w true j :=
    (firstPart _ j hj).trans (firstPart _ j hj).symm
  by_contra h
  have bad (c : Bool) : ∃ q, 0 < q ∧ q ≤ m ∧
      ∀ j, j+q < p+m → w c j = w c (j+q) := by
    apply shorten_pad (p := p) (m := m) (by omega) u c
    by_contra! none
    exact h ⟨w c,firstPart c,fun j _ => (shift c j).symm,
      fun q hq hqp hper => by obtain ⟨j,hj,hj'⟩ := none q hq hqp; exact hj' (hper j hj)⟩
  obtain ⟨q,hq,qm,Q⟩ := bad false
  obtain ⟨r,hr,rm,R⟩ := bad true
  let i := m+p-q-r
  have x : w false i = true := by
    rw [Q _ (by dsimp [i]; omega), show i+q=m-r+p by dsimp [i]; omega, shift,
      agrees _ (by omega), R _ (by omega),Nat.sub_add_cancel rm]
    simp [w,Nat.mod_eq_of_lt hp]
  have y : w true i = false := by
    rw [R _ (by dsimp [i]; omega), show i+r=m-q+p by dsimp [i]; omega, shift,
      ← agrees _ (by omega), Q _ (by omega),Nat.sub_add_cancel qm]
    simp [w,Nat.mod_eq_of_lt hp]
  by_cases hi : i%p < m
  · simp [w,hi] at x y
    simp [x] at y
  · simp [w,hi] at x


/-- Subtract periods when they fit together. -/
private theorem subtract_shift {n p q : ℕ} {w : ℕ → Bool}
    (hp : ∀ j, j+p < n → w j = w (j+p))
    (hq : ∀ j, j+q < n → w j = w (j+q))
    (hle : p ≤ q) (hfit : p+q ≤ n) :
    ∀ j, j+(q-p) < n → w j = w (j+(q-p)) := by
  intro j hj
  by_cases h : j+q < n
  · rw [hq j h,hp (j+(q-p)) (by omega), show j+(q-p)+p=j+q by omega]
  · have h1 := hp (j-p) (by omega)
    have h2 := hq (j-p) (by omega)
    rw [show j-p+p=j by omega] at h1
    rw [show j-p+q=j+(q-p) by omega] at h2
    exact h1.symm.trans h2

/-- A period at most half the length detects exactly a divisor sum
    of classes indexed by the smallest positive period. -/
private theorem least_dvd {n p q : ℕ} {w : ℕ → Bool}
    (hp : 0 < p)
    (per : ∀ j, j+p < n → w j = w (j+p))
    (hmin : ∀ t : ℕ, 0 < t → t < p → ¬ (∀ j, j+t < n → w j = w (j+t)))
    (fit : 2*q ≤ n) :
    (∀ j, j+q < n → w j = w (j+q)) ↔ p ∣ q := by
  constructor
  · induction q using Nat.strong_induction_on with
    | h q ih =>
      intro hq
      by_cases hz : q = 0
      · simp [hz]
      have pq : p ≤ q := le_of_not_gt fun h => hmin q (by omega) h hq
      have d := ih (q-p) (by omega) (by omega) (subtract_shift per hq pq (by omega))
      simpa [Nat.sub_add_cancel pq] using dvd_add d (dvd_refl p)
  · rintro ⟨k,rfl⟩
    clear fit
    intro j hj
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc] at hj ⊢
      exact (ih (by omega)).trans (per _ hj)

/-- The prefix can be continued as a p-periodic word, including
    the boundary case where its length is exactly p. -/
private theorem continue_period {p m : ℕ} (hp : 0 < p)
    (u : ℕ → Bool) (hu : ∀ i, i+p < m → u i = u (i+p)) :
    ∃ w : ℕ → Bool, (∀ i, i < m → w i = u i) ∧ (∀ i, w i = w (i+p)) := by
  refine ⟨fun i => u (i%p),?_,fun i => by simp⟩
  intro i hi
  change u (i%p) = u i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases lt : i < p
    · rw [Nat.mod_eq_of_lt lt]
    · have e : i-p+p=i := by omega
      have ht := hu (i-p) (by omega)
      rw [e] at ht
      have eq : i%p = (i-p)%p := by nth_rw 1 [←e]; simp
      exact (congrArg u eq).trans ((ih (i-p) (by omega) (by omega)).trans ht)

/-- On extending a p-periodic word, a short shift q across the join
    corresponds to the two complementary shifts q and p−q in the prefix. -/
private theorem cross {p m q : ℕ} (h : p ≤ m) (hq : q ≤ p) (w : ℕ → Bool)
    (hp : ∀ j, j+p < p+m → w j = w (j+p)) :
    (∀ j, j+q < p+m → w j = w (j+q)) ↔
      (∀ j, j+q < m → w j = w (j+q)) ∧
      (∀ j, j+(p-q) < m → w j = w (j+(p-q))) := by
  constructor
  · intro h₁
    exact ⟨fun j hj => h₁ j (by omega),fun j hj =>
      subtract_shift h₁ hp hq (by omega) j (by omega)⟩
  rintro ⟨a,b⟩ j hj
  by_cases h1 : j+q < m
  · exact a j h1
  let t := j+q-p
  have ht : t+p = j+q := by dsimp [t]; omega
  have ht' := hp t (by omega)
  rw [ht] at ht'
  apply Eq.trans _ ht'
  by_cases h2 : j < p
  · have h3 := b t (by dsimp [t]; omega)
    rw [show t+(p-q)=j by dsimp [t]; omega] at h3
    exact h3.symm
  · have h3 := hp (j-p) (by omega)
    have h4 := a (j-p) (by omega)
    rw [show j-p+p=j by omega] at h3
    rw [show j-p+q=t by dsimp [t]; omega] at h4
    exact h3.symm.trans h4


/- The counts admit a triangular recurrence using integers and finite
    sets of lengths alone. No search over binary words is needed. -/
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 4096 in
theorem border_count :
    ∃ F : ℕ → Finset ℕ → ℤ, (∀ n, F n ∅ = a n) ∧
      (F 0 ∅ = 1) ∧
      (∀ n B, F n (insert n B) = F n B) ∧
      (∀ n p B, 0 < p → 2*p ≤ n → (∀ b ∈ B, b ≤ n-p) →
        F n (insert (n-p) B) = F (n-p) (insert (n-2*p) B)) ∧
      (∀ n B, 0 < n → (∀ b ∈ B, 2*b < n) →
        F n B =
          (∑ m ∈ (range ((n+1)/2)).filter (fun m => ∀ b ∈ B, b ≤ m), F m B) +
          ∑ p ∈ Icc 1 (n/2), ∑ d ∈ p.divisors,
            ArithmeticFunction.moebius (p/d) * F (n-d) (insert (n-2*d) B)) := by
  classical
  let P (w : ℕ → Bool) (n p : ℕ) := ∀ j, j+p < n → w j = w (j+p)
  let spec (n : ℕ) (w : ℕ → Bool) :=
    (range (n+1)).filter fun b => P w n (n-b)
  let G (n : ℕ) := ((range (n+1)).powerset).filter fun s => ∃ w, spec n w = s
  let family (n : ℕ) (B : Finset ℕ) := (G n).filter fun s => B ⊆ s
  let F (n : ℕ) (B : Finset ℕ) : ℤ := (family n B).card

  have mark {w : ℕ → Bool} {n b : ℕ} : b ∈ spec n w ↔ b ≤ n ∧ P w n (n-b) := by
    simp [spec]
  have per {w : ℕ → Bool} {n d : ℕ} (hd : d ≤ n) :
      n-d ∈ spec n w ↔ P w n d := by
    rw [mark, Nat.sub_sub_self hd]
    simp
  have edge (w : ℕ → Bool) (n : ℕ) : n ∈ spec n w := by
    rw [mark, Nat.sub_self]
    simp [P]
  have family_mem {s B : Finset ℕ} {n : ℕ} :
      s ∈ family n B ↔ (∃ w, spec n w = s) ∧ B ⊆ s := by
    simp only [family,G,mem_filter,mem_powerset]
    constructor
    · exact fun h => ⟨h.1.2,h.2⟩
    · rintro ⟨⟨w,rfl⟩,h⟩
      exact ⟨⟨filter_subset _ _, w,rfl⟩,h⟩
  have fam {B : Finset ℕ} {w : ℕ → Bool} {n : ℕ} :
      spec n w ∈ family n B ↔ B ⊆ spec n w := by
    rw [family_mem]
    exact ⟨And.right,fun h => ⟨⟨w,rfl⟩,h⟩⟩
  have agree {u v : ℕ → Bool} {n : ℕ} (h : ∀ j, j < n → u j = v j) :
      spec n u = spec n v := by
    ext b
    rw [mark,mark]
    refine and_congr_right fun _ => ⟨fun hu j hj => ?_,fun hv j hj => ?_⟩
    · rw [← h j (by omega),← h _ hj,hu j hj]
    · rw [h j (by omega),h _ hj,hv j hj]
  have cut {w : ℕ → Bool} {n m : ℕ} (hm : m ∈ spec n w) {b : ℕ}
      (h : b ≤ m) : b ∈ spec n w ↔ b ∈ spec m w := by
    obtain ⟨hm,hp⟩ := mark.mp hm
    rw [mark,mark, and_iff_right (h.trans hm), and_iff_right h]
    constructor
    · intro hb j hj
      have h1 := hb j (by omega)
      have h2 := hp (j+(m-b)) (by omega)
      rw [show j+(m-b)+(n-m) = j+(n-b) by omega] at h2
      exact h1.trans h2.symm
    · intro hb j hj
      have h1 := hb j (by omega)
      have h2 := hp (j+(m-b)) (by omega)
      rw [show j+(m-b)+(n-m) = j+(n-b) by omega] at h2
      exact h1.trans h2
  have restrict_spec {w : ℕ → Bool} {n m : ℕ} (hm : m ∈ spec n w) :
      (spec n w).filter (· ≤ m) = spec m w := by
    ext b
    rw [mem_filter]
    exact ⟨fun h => (cut hm h.2).mp h.1,fun h =>
      ⟨(cut hm (mark.mp h).1).mpr h,(mark.mp h).1⟩⟩

  -- Reversal of lengths identifies these sets with the problem's
  -- autocorrelations. Keep the zero border separate when n = 0.
  have same (n : ℕ) : F n ∅ = a n := by
    let rev (s : Finset ℕ) := (s.erase 0).image fun b => n-b
    have rev_eq (w : ℕ → Bool) :
        rev (spec n w) = autocorrelation (fun i : Fin n => w i) := by
      ext p
      simp only [rev,mem_image,mem_erase,autocorrelation,mem_filter,mem_range]
      constructor
      · rintro ⟨b,⟨hb,hb'⟩,rfl⟩
        obtain ⟨le,h⟩ := mark.mp hb'
        exact ⟨by omega, fun i hi => h i hi⟩
      · rintro ⟨hp,h⟩
        refine ⟨n-p,⟨by omega,(per hp.le).mpr ?_⟩,by omega⟩
        exact fun j hj => h ⟨j,by omega⟩ hj
    have rev_mem (w : ℕ → Bool) {b : ℕ} (hb : 0 < b) (le : b ≤ n) :
        n-b ∈ rev (spec n w) ↔ b ∈ spec n w := by
      simp only [rev, mem_image, mem_erase]
      constructor
      · rintro ⟨d,⟨_,hd⟩,e⟩
        have := (mark.mp hd).1
        rwa [show b=d by omega]
      · exact fun h => ⟨b,⟨hb.ne',h⟩,rfl⟩
    unfold F a
    apply Int.ofNat_inj.mpr
    refine card_bij (fun s _ => rev s) ?_ ?_ ?_
    · intro s hs
      obtain ⟨⟨w,rfl⟩,_⟩ := family_mem.mp hs
      exact mem_image.mpr ⟨_,mem_univ _,(rev_eq w).symm⟩
    · intro s hs t ht e
      obtain ⟨⟨w,rfl⟩,_⟩ := family_mem.mp hs
      obtain ⟨⟨v,rfl⟩,_⟩ := family_mem.mp ht
      change rev (spec n w) = rev (spec n v) at e
      ext b
      by_cases hz : b=0
      · subst b
        simp [mark,P]
      by_cases hle : b ≤ n
      · rw [← rev_mem w (by omega : 0 < b) hle,← rev_mem v (by omega : 0 < b) hle,e]
      · simp [mark,hle]
    · intro t ht
      obtain ⟨u,_,rfl⟩ := mem_image.mp ht
      let w (j : ℕ) := if h : j < n then u ⟨j,h⟩ else false
      refine ⟨spec n w,fam.mpr (empty_subset _),?_⟩
      have hw : (fun i : Fin n => w i) = u := by funext i; simp [w]
      change rev (spec n w) = _
      exact (rev_eq w).trans (congrArg autocorrelation hw)

  have zero : F 0 ∅ = 1 := by
    have e : family 0 ∅ = {spec 0 (fun _ => true)} := by
      ext s
      rw [family_mem,mem_singleton]
      constructor
      · rintro ⟨⟨w,rfl⟩,_⟩
        exact agree (by simp)
      · rintro rfl
        exact ⟨⟨_,rfl⟩, empty_subset _⟩
    simp [F,e]
  have insert_edge (n : ℕ) (B : Finset ℕ) : F n (insert n B) = F n B := by
    have h : family n (insert n B) = family n B := by
      ext s
      rw [family_mem,family_mem]
      refine and_congr_right ?_
      rintro ⟨w,rfl⟩
      simp [insert_subset_iff, edge]
    simp [F,h]

  -- In the overlapping case, restriction does not lose information.
  have saved {p m : ℕ} (hpm : p ≤ m) {w v : ℕ → Bool}
      (hw : P w (p+m) p) (hv : P v (p+m) p) (h : spec m w = spec m v) :
      spec (p+m) w = spec (p+m) v := by
    have equiv (q : ℕ) (hle : q ≤ m) : P w m q ↔ P v m q := by
      rw [← per hle,h,per hle]
    have mw : m ∈ spec (p+m) w := by simpa [mark] using hw
    have mv : m ∈ spec (p+m) v := by simpa [mark] using hv
    ext b
    by_cases smaller : b ≤ m
    · rw [cut mw smaller,cut mv smaller,h]
    rw [mark,mark]
    refine and_congr_right fun hbn => ?_
    let q := p+m-b
    have hq : q ≤ p := by dsimp [q]; omega
    change (∀ j, j+q < p+m → w j = w (j+q)) ↔ ∀ j, j+q < p+m → v j = v (j+q)
    rw [cross hpm hq w hw,cross hpm hq v hv]
    exact and_congr (equiv _ (by omega)) (equiv _ (by omega))

  have restrict_marks {n m : ℕ} {B : Finset ℕ} (hB : ∀ b ∈ B, b ≤ m)
      {w : ℕ → Bool} (hm : m ∈ spec n w) :
      B ⊆ spec n w ↔ B ⊆ spec m w :=
    ⟨fun h b hb => (cut hm (hB b hb)).mp (h hb),
     fun h b hb => (cut hm (hB b hb)).mpr (h hb)⟩

  have contract (n p : ℕ) (B : Finset ℕ) (hp : 0 < p) (h : 2*p ≤ n)
      (hB : ∀ b ∈ B, b ≤ n-p) : F n (insert (n-p) B) =
        F (n-p) (insert (n-2*p) B) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p ≤ n)
    rw [Nat.add_sub_cancel_left,show p+m-2*p=m-p by omega]
    rw [Nat.add_sub_cancel_left] at hB
    have hpm : p ≤ m := by omega
    have eqp (v : ℕ → Bool) : m ∈ spec (p+m) v ↔ P v (p+m) p := by simp [mark]
    unfold F
    apply Int.ofNat_inj.mpr
    refine card_bij (fun s _ => s.filter (· ≤ m)) ?_ ?_ ?_
    · intro s hs
      obtain ⟨⟨w,rfl⟩,hb⟩ := family_mem.mp hs
      obtain ⟨h1,h2⟩ := insert_subset_iff.mp hb
      rw [restrict_spec h1,fam,insert_subset_iff,per hpm]
      exact ⟨fun j hj => (eqp _).mp h1 j (by omega),(restrict_marks hB h1).mp h2⟩
    · intro s hs t ht e
      obtain ⟨⟨w,rfl⟩,h1⟩ := family_mem.mp hs
      obtain ⟨⟨v,rfl⟩,h2⟩ := family_mem.mp ht
      have mw := (insert_subset_iff.mp h1).1
      have mv := (insert_subset_iff.mp h2).1
      rw [restrict_spec mw,restrict_spec mv] at e
      exact saved hpm ((eqp _).mp mw) ((eqp _).mp mv) e
    · intro s hs
      obtain ⟨⟨w,rfl⟩,hb⟩ := family_mem.mp hs
      obtain ⟨h1,h2⟩ := insert_subset_iff.mp hb
      obtain ⟨v,hv,ph⟩ := continue_period hp w ((per hpm).mp h1)
      have hv' : spec m v = spec m w := agree hv
      have mv := (eqp v).mpr fun j _ => ph j
      refine ⟨spec (p+m) v,fam.mpr (insert_subset_iff.mpr ⟨mv,?_⟩),?_⟩
      · rw [restrict_marks hB mv,hv']
        exact h2
      · rw [restrict_spec mv,hv']

  -- The least positive period includes n for an unbordered word.
  let least (n : ℕ) (s : Finset ℕ) :=
    (insert n (((s.erase n).image fun b => n-b))).min' (by simp)
  have least_le (n : ℕ) (s : Finset ℕ) : least n s ≤ n :=
    min'_le _ _ (mem_insert_self _ _)
  have min_le {n q : ℕ} {w : ℕ → Bool} (hq : 0 < q) (h : P w n q) :
      least n (spec n w) ≤ q := by
    by_cases fit : q ≤ n
    · exact min'_le _ _ (mem_insert_of_mem (mem_image.mpr
        ⟨n-q,mem_erase.mpr ⟨by omega,(per fit).mpr h⟩,by omega⟩))
    exact (least_le _ _).trans (by omega)
  have min_spec {n : ℕ} (hn : 0 < n) (w : ℕ → Bool) :
      0 < least n (spec n w) ∧ P w n (least n (spec n w)) := by
    have h : least n (spec n w) ∈ insert n ((spec n w).erase n |>.image
        (fun b => n-b)) := min'_mem _ _
    rcases mem_insert.mp h with e | h
    · rw [e]
      exact ⟨hn, fun j hj => by omega⟩
    obtain ⟨b,hb,e⟩ := mem_image.mp h
    obtain ⟨hb1,hb2⟩ := mem_erase.mp hb
    obtain ⟨hbn,pp⟩ := mark.mp hb2
    rw [← e]
    exact ⟨by omega, pp⟩
  have min_iff {p n : ℕ} (hp : 0 < p) (hle : p ≤ n) (w : ℕ → Bool) :
      least n (spec n w) = p ↔
      P w n p ∧ ∀ q, 0 < q → q < p → ¬ P w n q := by
    have ⟨lpos,lper⟩ := min_spec (by omega : 0 < n) w
    constructor
    · rintro rfl
      exact ⟨lper,fun _ hq ht hq' => (min_le hq hq').not_gt ht⟩
    · rintro ⟨hpp,hsmall⟩
      exact le_antisymm (min_le hp hpp) (le_of_not_gt fun hl => hsmall _ lpos hl lper)

  let count (n : ℕ) (B : Finset ℕ) (p : ℕ) : ℤ :=
    ((family n B).filter fun s => least n s = p).card
  have contain {w : ℕ → Bool} {n m : ℕ} (hm : m < n)
      (hc : least n (spec n w) = n-m) : m ∈ spec n w := by
    exact mark.mpr ⟨hm.le,((min_iff (by omega : 0 < n-m) (by omega) w).mp hc).1⟩
  have bound {w : ℕ → Bool} {n m : ℕ} {b : ℕ}
      (hc : least n (spec n w) = n-m) (hb : b ∈ spec n w) (lt : b < n) :
      b ≤ m := by
    have q := min_le (by omega : 0 < n-b) (mark.mp hb).2
    omega

  have erasing {n m : ℕ} {w : ℕ → Bool} (hm : m < n)
      (e : least n (spec n w) = n-m) : (spec n w).erase n = spec m w := by
    rw [← restrict_spec (contain hm e)]
    ext b
    rw [mem_erase,mem_filter (p := fun a => a ≤ m)]
    constructor
    · rintro ⟨ne,hb⟩
      have := (mark.mp hb).1
      exact ⟨hb,bound e hb (by omega)⟩
    · rintro ⟨hb,le⟩
      exact ⟨by omega,hb⟩
  have gap (n m : ℕ) (B : Finset ℕ) (h : 2*m < n)
      (hB : ∀ b ∈ B, b ≤ m) : count n B (n-m) = F m B := by
    unfold count F
    apply Int.ofNat_inj.mpr
    refine card_bij (fun s _ => s.erase n) ?_ ?_ ?_
    · intro s hs
      obtain ⟨hs,e⟩ := mem_filter.mp hs
      obtain ⟨⟨w,rfl⟩,hs⟩ := family_mem.mp hs
      have mm := contain (by omega : m < n) e
      rw [erasing (by omega : m < n) e,fam]
      exact (restrict_marks hB mm).mp hs
    · intro s hs t ht e
      obtain ⟨⟨w,rfl⟩,_⟩ := family_mem.mp (mem_filter.mp hs).1
      obtain ⟨⟨v,rfl⟩,_⟩ := family_mem.mp (mem_filter.mp ht).1
      simpa only [insert_erase (edge w n),insert_erase (edge v n)] using
        congrArg (insert n : Finset ℕ → Finset ℕ) e
    · intro s hs
      obtain ⟨⟨w,rfl⟩,hs⟩ := family_mem.mp hs
      obtain ⟨v,first,hp,nq⟩ := pad (show m < n-m by omega) w
      rw [Nat.sub_add_cancel (by omega : m ≤ n)] at hp nq
      have e := (min_iff (show 0 < n-m by omega) (by omega) v).mpr ⟨hp,nq⟩
      have mm := contain (by omega : m < n) e
      have same' : spec m v = spec m w := agree first
      refine ⟨spec n v,mem_filter.mpr ⟨fam.mpr ?_,e⟩,?_⟩
      · rw [restrict_marks hB mm,same']
        exact hs
      · exact (erasing (by omega : m < n) e).trans same'

  refine ⟨F,same,zero,insert_edge,contract,?_⟩
  intro n B hn short
  have divisors (p : ℕ) (hp : 0 < p) (ph : p ≤ n/2) :
      (∑ d ∈ p.divisors, count n B d) = F (n-p) (insert (n-2*p) B) := by
    rw [← contract n p B hp (by omega) (fun b hb => by have := short b hb; omega)]
    have E : ((family n B).filter fun s => least n s ∈ p.divisors) =
        family n (insert (n-p) B) := by
      ext s
      rw [mem_filter,family_mem,family_mem,insert_subset_iff]
      by_cases he : ∃ w, spec n w = s
      · obtain ⟨w,rfl⟩ := he
        have ma := (min_spec hn w).1
        have H := (min_iff ma (least_le _ _) w).mp rfl
        have e : P w n p ↔ least n (spec n w) ∣ p :=
          least_dvd ma H.1 H.2 (by omega)
        rw [per (by omega : p ≤ n),Nat.mem_divisors,e]
        exact ⟨fun h => ⟨h.1.1,h.2.1,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1,hp.ne'⟩⟩
      · simp [he]
    unfold F count
    rw [← E,← sum_card_fiberwise_eq_card_filter, Nat.cast_sum]
  have inv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (f := count n B) (g := fun d => F (n-d) (insert (n-2*d) B))
    (Set.Icc 1 (n/2)) (by
      intro k l h hl
      exact ⟨Nat.pos_of_dvd_of_pos h hl.1,(Nat.le_of_dvd hl.1 h).trans hl.2⟩)).mp
    (fun p hp hp' => divisors p hp hp'.2)
  have mobius (p : ℕ) (hp : p ∈ Icc 1 (n/2)) :
      count n B p = ∑ d ∈ p.divisors,
        ArithmeticFunction.moebius (p/d) * F (n-d) (insert (n-2*d) B) := by
    have hh := mem_Icc.mp hp
    rw [← inv p hh.1 hh]
    simp only [Int.cast_id]
    exact Nat.sum_divisorsAntidiagonal'
      (fun a b => ArithmeticFunction.moebius a * F (n-b) (insert (n-2*b) B))
  let t := (range ((n+1)/2)).filter (fun m => ∀ b ∈ B, b ≤ m)
  have big (m : ℕ) (hm : m ∈ t) :
      F m B = (((family n B).filter fun s => n - least n s = m).card : ℤ) := by
    obtain ⟨hm,hb⟩ := mem_filter.mp hm
    have hlt := mem_range.mp hm
    rw [← gap n m B (by omega) hb]
    unfold count
    congr 2
    ext s
    simp only [mem_filter]
    have hle := least_le n s
    refine and_congr_right fun _ => ?_
    omega
  have group : ((family n B).filter fun s => n - least n s ∈ t) =
      ((family n B).filter fun s => least n s ∉ Icc 1 (n/2)) := by
    ext s
    simp only [mem_filter]
    refine and_congr_right ?_
    intro hs
    obtain ⟨⟨w,rfl⟩,hB⟩ := family_mem.mp hs
    have h1 := least_le n (spec n w)
    have h2 := (min_spec hn w).1
    simp only [t,mem_filter,mem_range,mem_Icc]
    constructor
    · omega
    · intro he
      refine ⟨by omega,?_⟩
      intro b hb
      have := short b hb
      exact bound (w := w) (n := n) (m := n-least n (spec n w))
        (Nat.sub_sub_self h1).symm (hB hb) (by omega)
  rw [sum_congr (rfl : t=t) big,← sum_congr rfl mobius]
  unfold count F
  rw [← Nat.cast_sum,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,
    sum_card_fiberwise_eq_card_filter,group,add_comm,← Nat.cast_add,
    card_filter_add_card_filter_not]

/-- Collect the Möbius terms by the period that is imposed,
    so every contracted subproblem occurs only once. -/
theorem collect (h : ℕ) (v : ℕ → ℤ) :
    (∑ p ∈ Icc 1 h, ∑ d ∈ p.divisors, ArithmeticFunction.moebius (p/d) * v d) =
      ∑ d ∈ Icc 1 h, (∑ j ∈ Icc 1 (h/d), ArithmeticFunction.moebius j) * v d := by
  simp_rw [Finset.sum_mul]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun i _ => ⟨i.2, i.1 / i.2⟩) (fun i _ => ⟨i.2*i.1,i.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p,d⟩ hi
    simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at hi ⊢
    have hd : 0 < d := Nat.pos_of_dvd_of_pos hi.2.1 hi.1.1
    have hdp := Nat.le_of_dvd hi.1.1 hi.2.1
    exact ⟨⟨hd,hdp.trans hi.1.2⟩,Nat.div_pos hdp hd,Nat.div_le_div_right hi.1.2⟩
  · rintro ⟨d,k⟩ hi
    simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at hi ⊢
    have pos : 0 < k*d := Nat.mul_pos hi.2.1 hi.1.1
    exact ⟨⟨pos,(Nat.le_div_iff_mul_le hi.1.1).mp hi.2.2⟩,dvd_mul_left _ _,pos.ne'⟩
  · rintro ⟨p,d⟩ hi
    have hd := Nat.dvd_of_mem_divisors (mem_sigma.mp hi).2
    simp [Nat.div_mul_cancel hd]
  · rintro ⟨d,k⟩ hi
    have hd : 0 < d := (mem_Icc.mp (mem_sigma.mp hi).1).1
    simp [Nat.mul_div_cancel _ hd]
  · intros
    rfl

/-- The middle band has weight one and the intervening band has
    weight zero. The remaining shifts are at most one sixth of n. -/
theorem isolate (n : ℕ) (v : ℕ → ℤ) :
    (∑ d ∈ Icc 1 (n/2), (∑ j ∈ Icc 1 (n/2/d), ArithmeticFunction.moebius j) * v d) =
      (∑ d ∈ Ioc (n/4) (n/2), v d) +
      ∑ d ∈ Icc 1 (n/6), (∑ j ∈ Icc 1 (n/2/d), ArithmeticFunction.moebius j) * v d := by
  let M (t : ℕ) : ℤ := ∑ j ∈ Icc 1 t, ArithmeticFunction.moebius j
  have one : M 1 = 1 := by simp [M]
  have two : M 2 = 0 := by
    have eq : Icc 1 (2:ℕ) = {1,2} := by ext i; simp; omega
    simp [M,eq,ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  dsimp only [M] at one two
  rw [← sum_filter_add_sum_filter_not _ (fun d => n/4 < d)]
  congr 1
  · rw [show (Icc 1 (n/2)).filter (fun d => n/4 < d) = Ioc (n/4) (n/2) by
      ext i; simp; omega]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
    have H := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
      (by omega : n/2 < 2*d)
    have e : n/2/d = 1 := by have := Nat.div_pos hu (by omega); omega
    rw [e,one,one_mul]
  · symm
    refine sum_subset ?_ ?_
    · intro d hd
      simp only [mem_Icc,mem_filter] at hd ⊢
      omega
    · intro d hd hnot
      simp only [mem_Icc,mem_filter] at hd hnot
      have H := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
        (by omega : n/2 < 3*d)
      have L := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
        (by omega : 2*d ≤ n/2)
      rw [show n/2/d=2 by omega,two,zero_mul]

/-- An equivalent recurrence whose summands use the Mertens function. -/
theorem grouped :
    ∃ F : ℕ → Finset ℕ → ℤ, (∀ n, F n ∅ = a n) ∧
      (F 0 ∅ = 1) ∧
      (∀ n B, F n (insert n B) = F n B) ∧
      (∀ n p B, 0 < p → 2*p ≤ n → (∀ b ∈ B, b ≤ n-p) →
        F n (insert (n-p) B) = F (n-p) (insert (n-2*p) B)) ∧
      (∀ n B, 0 < n → (∀ b ∈ B, 2*b < n) →
        F n B =
          (∑ m ∈ (range ((n+1)/2)).filter (fun m => ∀ b ∈ B, b ≤ m), F m B) +
          ∑ d ∈ Icc 1 (n/2), (∑ j ∈ Icc 1 (n/2/d), ArithmeticFunction.moebius j) *
            F (n-d) (insert (n-2*d) B)) := by
  obtain ⟨F,h,z,t,r,s⟩ := border_count
  refine ⟨F,h,z,t,r,?_⟩
  intro n B hn hb
  rw [s n B hn hb,collect]


/-- Every entry with valid marks is determined by the recurrence.
    First discard the full length, then use the largest remaining
    mark for a contraction whenever a long border is prescribed. -/
theorem unique (F G : ℕ → Finset ℕ → ℤ)
    (hF : (F 0 ∅ = 1) ∧
      (∀ n B, F n (insert n B) = F n B) ∧
      (∀ n p B, 0 < p → 2*p ≤ n → (∀ b ∈ B, b ≤ n-p) →
        F n (insert (n-p) B) = F (n-p) (insert (n-2*p) B)) ∧
      (∀ n B, 0 < n → (∀ b ∈ B, 2*b < n) →
        F n B =
          (∑ m ∈ (range ((n+1)/2)).filter (fun m => ∀ b ∈ B, b ≤ m), F m B) +
          ∑ d ∈ Icc 1 (n/2), (∑ j ∈ Icc 1 (n/2/d), ArithmeticFunction.moebius j) *
            F (n-d) (insert (n-2*d) B)))
    (hG : (G 0 ∅ = 1) ∧
      (∀ n B, G n (insert n B) = G n B) ∧
      (∀ n p B, 0 < p → 2*p ≤ n → (∀ b ∈ B, b ≤ n-p) →
        G n (insert (n-p) B) = G (n-p) (insert (n-2*p) B)) ∧
      (∀ n B, 0 < n → (∀ b ∈ B, 2*b < n) →
        G n B =
          (∑ m ∈ (range ((n+1)/2)).filter (fun m => ∀ b ∈ B, b ≤ m), G m B) +
          ∑ d ∈ Icc 1 (n/2), (∑ j ∈ Icc 1 (n/2/d), ArithmeticFunction.moebius j) *
            G (n-d) (insert (n-2*d) B))) :
    ∀ n B, (∀ b ∈ B, b ≤ n) → F n B = G n B := by
  obtain ⟨F0,Fedge,Fcon,Fsum⟩ := hF
  obtain ⟨G0,Gedge,Gcon,Gsum⟩ := hG
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    suffices claim : ∀ B, (∀ b ∈ B, b < n) → F n B = G n B by
      intro B h
      have eq : insert n B = insert n (B.erase n) := by ext b; simp; tauto
      rw [← Fedge n B,← Gedge n B,eq,Fedge,Gedge,claim]
      intro b hb
      obtain ⟨ne,inB⟩ := mem_erase.mp hb
      exact lt_of_le_of_ne (h _ inB) ne
    intro B h
    by_cases hn : n = 0
    · subst n
      have e : B = ∅ := eq_empty_of_forall_notMem fun b hb => Nat.not_lt_zero _ (h b hb)
      rw [e,F0,G0]
    by_cases sm : ∀ b ∈ B, 2*b < n
    · rw [Fsum _ _ (by omega) sm,Gsum _ _ (by omega) sm]
      congr 1
      · refine sum_congr rfl fun m hm => ih m ?_ B (mem_filter.mp hm).2
        have := mem_range.mp (mem_filter.mp hm).1
        omega
      · refine sum_congr rfl fun d hd => ?_
        obtain ⟨l,u⟩ := mem_Icc.mp hd
        congr 1
        refine ih _ (by omega) _ ?_
        intro b hb
        rcases mem_insert.mp hb with rfl | e
        · omega
        · have := sm _ e
          omega
    · push Not at sm
      obtain ⟨t,ht,ht'⟩ := sm
      let m := B.max' ⟨t,ht⟩
      have hm : m ∈ B := max'_mem _ _
      have maxb : ∀ b ∈ B, b ≤ m := fun b hb => le_max' B b hb
      have hmn := h m hm
      have tm := maxb t ht
      have fp : ∀ b ∈ B, b ≤ n-(n-m) := by rwa [Nat.sub_sub_self hmn.le]
      have e : insert (n-(n-m)) B = B := by rw [Nat.sub_sub_self hmn.le,insert_eq_of_mem hm]
      have ef := Fcon n (n-m) B (by omega) (by omega) fp
      have eg := Gcon n (n-m) B (by omega) (by omega) fp
      rw [e] at ef eg
      rw [ef,eg]
      refine ih _ (by omega) _ ?_
      intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · omega
      · exact fp _ hb

/-- Contract all repeated copies at once. If the other prescribed
    lengths are at most p, the result uses a word shorter than 2p. -/
theorem jump (F : ℕ → Finset ℕ → ℤ)
    (h : ∀ n p B, 0 < p → 2*p ≤ n → (∀ b ∈ B, b ≤ n-p) →
      F n (insert (n-p) B) = F (n-p) (insert (n-2*p) B))
    (p : ℕ) (hp : 0 < p) (B : Finset ℕ) (hb : ∀ b ∈ B, b ≤ p) :
    ∀ n : ℕ, p ≤ n → F n (insert (n-p) B) = F (p+n%p) (insert (n%p) B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have eq : (n-p)%p = n%p := by
      nth_rw 2 [←Nat.sub_add_cancel hn]
      rw [Nat.add_mod_right]
    by_cases fit : 2*p ≤ n
    · rw [h n p B hp fit (fun b h' => (hb _ h').trans (by omega)),
        show n-2*p=n-p-p by omega,ih (n-p) (by omega) (by omega),eq]
    · have e : n%p = n-p := eq.symm.trans (Nat.mod_eq_of_lt (by omega))
      rw [e, Nat.add_sub_of_le hn]

/-- The right side at empty marks consists of two separated bands. -/
theorem bands (F : ℕ → Finset ℕ → ℤ)
    (h : (F 0 ∅ = 1) ∧
      (∀ n B, F n (insert n B) = F n B) ∧
      (∀ n p B, 0 < p → 2*p ≤ n → (∀ b ∈ B, b ≤ n-p) →
        F n (insert (n-p) B) = F (n-p) (insert (n-2*p) B)) ∧
      (∀ n B, 0 < n → (∀ b ∈ B, 2*b < n) →
        F n B =
          (∑ m ∈ (range ((n+1)/2)).filter (fun m => ∀ b ∈ B, b ≤ m), F m B) +
          ∑ d ∈ Icc 1 (n/2), (∑ j ∈ Icc 1 (n/2/d), ArithmeticFunction.moebius j) *
            F (n-d) (insert (n-2*d) B))) :
    let D (n : ℕ) := (∑ m ∈ range ((n+1)/2), F m ∅) +
        ∑ d ∈ Ioc (n/4) (n/2), F (d+n%d) {n%d}
    let R (n : ℕ) := ∑ d ∈ Icc 1 (n/6),
        (∑ j ∈ Icc 1 (n/2/d), ArithmeticFunction.moebius j) * F (d+n%d) {n%d}
    ∀ n : ℕ, 0 < n → F n ∅ = D n + R n := by
  intro D R n hn
  have e (d : ℕ) (hd : d ∈ Icc 1 (n/2)) :
      F (n-d) (insert (n-2*d) ∅) = F (d+n%d) {n%d} := by
    obtain ⟨l,u⟩ := mem_Icc.mp hd
    exact (h.2.2.1 n d ∅ l (by omega) (by simp)).symm.trans
      (jump F h.2.2.1 d l ∅ (by simp) n (by omega))
  rw [h.2.2.2 n ∅ hn (by simp),
    sum_congr (rfl : Icc 1 (n/2) = _) (fun d hd =>
      congrArg (fun k => (∑ j ∈ Icc 1 (n/2/d), ArithmeticFunction.moebius j) * k) (e d hd)),
    isolate]
  simp [D,R,add_assoc]

end OMA.MarkedBorders

namespace OMA.R_oeis_a005434_R2

open Finset
open OMA.MarkedBorders

/-- The free term and shifts d in (n/4,n/2] supply a positive margin.
    The scale is the count at one quarter of the later starting length. -/
def H1 : Prop :=
  ∀ F : ℕ → Finset ℕ → ℤ,
      (F 0 ∅ = 1) →
      (∀ n B, F n (insert n B) = F n B) →
      (∀ n p B, 0 < p → 2*p ≤ n → (∀ b ∈ B, b ≤ n-p) →
        F n (insert (n-p) B) = F (n-p) (insert (n-2*p) B)) →
      (∀ n B, 0 < n → (∀ b ∈ B, 2*b < n) →
        F n B =
          (∑ m ∈ (range ((n+1)/2)).filter (fun m => ∀ b ∈ B, b ≤ m), F m B) +
          ∑ d ∈ Icc 1 (n/2), (∑ j ∈ Icc 1 (n/2/d), ArithmeticFunction.moebius j) *
            F (n-d) (insert (n-2*d) B)) →
    let D (n : ℕ) := (∑ m ∈ range ((n+1)/2), F m ∅) +
        ∑ d ∈ Ioc (n/4) (n/2), F (d+n%d) {n%d}
    ∀ n : ℕ, 1 ≤ n →
      F ((n+12)/4) ∅ < 2 * (D (n+13) - D (n+12) - (D (n+1) - D n))

/-- The sum over shifts d ≤ n/6 can lose at most the same margin.
    Every term uses a marked word of length less than 2d ≤ n/3. -/
def H2 : Prop :=
  ∀ F : ℕ → Finset ℕ → ℤ,
      (F 0 ∅ = 1) →
      (∀ n B, F n (insert n B) = F n B) →
      (∀ n p B, 0 < p → 2*p ≤ n → (∀ b ∈ B, b ≤ n-p) →
        F n (insert (n-p) B) = F (n-p) (insert (n-2*p) B)) →
      (∀ n B, 0 < n → (∀ b ∈ B, 2*b < n) →
        F n B =
          (∑ m ∈ (range ((n+1)/2)).filter (fun m => ∀ b ∈ B, b ≤ m), F m B) +
          ∑ d ∈ Icc 1 (n/2), (∑ j ∈ Icc 1 (n/2/d), ArithmeticFunction.moebius j) *
            F (n-d) (insert (n-2*d) B)) →
    let R (n : ℕ) := ∑ d ∈ Icc 1 (n/6),
        (∑ j ∈ Icc 1 (n/2/d), ArithmeticFunction.moebius j) * F (d+n%d) {n%d}
    ∀ n : ℕ, 1 ≤ n →
      -F ((n+12)/4) ∅ ≤ 2 * (R (n+13) - R (n+12) - (R (n+1) - R n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005434.main := by
  intro h₁ h₂ n hn
  obtain ⟨F,ha,z,t,r,s⟩ := grouped
  have hd := h₁ F z t r s n hn
  have hr := h₂ F z t r s n hn
  have E := bands F ⟨z,t,r,s⟩
  rw [←ha,←ha,←ha,←ha,E (n+1) (by omega), E n hn, E (n+13) (by omega), E (n+12) (by omega)]
  linarith only [hd,hr]

end OMA.R_oeis_a005434_R2
