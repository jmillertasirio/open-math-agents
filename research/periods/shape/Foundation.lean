import Count

/-!
# Extending a binary period set by its least positive period

The elementary shift lemmas below are reproduced from Count.lean.
Use the two endpoints 0 and n in the period set throughout this file.
-/

namespace Gaps

open Finset

/-- Subtract periods when they fit together. -/
theorem subtract_shift {n p q : ℕ} {w : ℕ → Bool}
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
theorem least_dvd {n p q : ℕ} {w : ℕ → Bool}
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
theorem continue_period {p m : ℕ} (hp : 0 < p)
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
theorem cross {p m q : ℕ} (h : p ≤ m) (hq : q ≤ p) (w : ℕ → Bool)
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

def Shift (w : ℕ → Bool) (n p : ℕ) := ∀ j, j+p < n → w j = w (j+p)

def First (w : ℕ → Bool) (n p : ℕ) :=
  0<p ∧ Shift w n p ∧ ∀ d, 0<d → d<p → ¬Shift w n d

def spec (w : ℕ → Bool) (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun p => ∀ i : Fin n, ∀ _h : i.val+p<n, w i = w (i.val+p))

def put (p : ℕ) (s : Finset ℕ) : Finset ℕ := insert 0 (s.image (p+·))

def Possible (m p : ℕ) (s : Finset ℕ) :=
  0<p ∧ (m<p ∨ (p∈s ∧ ∀ d∈s, 0<d → d<p → ¬d∣p))

variable {n m p q : ℕ} {w u : ℕ → Bool}

theorem mark : p∈spec w n ↔ p≤n ∧ Shift w n p := by
  simp only [spec,mem_filter,mem_range,Nat.lt_succ_iff]
  refine and_congr_right (fun _ => ⟨fun h j k => ?_, fun h j k => h j k⟩)
  exact h ⟨j,by omega⟩ k

theorem endpoints (w : ℕ → Bool) (n : ℕ) :
    0∈spec w n ∧ n∈spec w n := by
  simp only [mark,Shift]
  exact ⟨⟨by omega,by simp⟩,⟨by omega,fun i h => by omega⟩⟩

theorem least_exists (w : ℕ → Bool) (hn : 0<n) : ∃ p, p≤n ∧ First w n p := by
  let s := (spec w n).erase 0
  have z : s.Nonempty := ⟨n,mem_erase.mpr ⟨hn.ne',(endpoints w n).2⟩⟩
  let p := s.min' z
  have t : p∈s := min'_mem s z
  obtain ⟨j,v⟩ := mem_erase.mp t
  obtain ⟨l,r⟩ := mark.mp v
  refine ⟨p,l,Nat.pos_of_ne_zero j,r,fun d hd e h => ?_⟩
  have f : d∈s := mem_erase.mpr ⟨hd.ne',mark.mpr ⟨by omega,h⟩⟩
  exact (not_le_of_gt e) (min'_le s _ f)

theorem fit {p m : ℕ} (h : Shift w (p+m) p) (_l : q≤ m) :
    Shift w (p+m) (p+q) ↔ Shift w m q := by
  constructor
  · intro e i k
    rw [e i (by omega),h (i+q) (by omega),show i+(p+q)=i+q+p by omega]
  intro e i k
  rw [show i+(p+q)=i+q+p by omega,←h (i+q) (by omega)]
  exact e i (by omega)

theorem cut (f : First w (p+m) p) :
    spec w (p+m) = put p (spec w m) := by
  ext d
  simp only [put,mem_insert,mem_image,mark]
  constructor
  · rintro ⟨a,b⟩
    by_cases z : d=0
    · exact Or.inl z
    have c := le_of_not_gt (fun v : d<p => f.2.2 d (by omega) v b)
    refine Or.inr ⟨d-p,⟨by omega,(fit f.2.1 (by omega)).mp ?_⟩,by omega⟩
    rwa [show p+(d-p)=d by omega]
  rintro (rfl|⟨i,⟨l,k⟩,rfl⟩)
  · exact mark.mp (endpoints _ _).1
  exact ⟨by omega,(fit f.2.1 l).mpr k⟩

theorem restriction (f : First w (p+m) p) : Possible m p (spec w m) := by
  refine ⟨f.1,or_iff_not_imp_left.mpr fun h => ?_⟩
  have l : p≤ m := by omega
  refine ⟨mark.mpr ⟨l,fun j h => f.2.1 j (by omega)⟩,?_⟩
  intro d hd x y dp
  have s : Shift w m (p-d) := by
    obtain ⟨b,eb⟩ := Nat.dvd_sub dp (dvd_refl d)
    rw [eb]
    clear eb
    intro j hj
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ,←Nat.add_assoc] at hj ⊢
      exact (ih (by omega)).trans ((mark.mp hd).2 _ hj)
  exact f.2.2 d x y ((cross l y.le w f.2.1).mpr ⟨(mark.mp hd).2,s⟩)

theorem same_spec (a : ∀ i, i< m → w i=u i) : spec w m=spec u m := by
  ext p
  simp only [mark,Shift]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun h =>
    by rw [a i (by omega),a _ h]

theorem extend (e : Possible m p (spec u m)) :
    ∃ w, First w (p+m) p ∧ spec w (p+m)=put p (spec u m) := by
  obtain ⟨h,g⟩ := e
  suffices ∃ w, (∀ i, i< m → w i=u i) ∧ First w (p+m) p by
    obtain ⟨w,j,q⟩ := this
    exact ⟨w,q,by rw [cut q,same_spec j]⟩
  rcases g with l|⟨y,v⟩
  · obtain ⟨w,x,k,z⟩ := OMA.MarkedBorders.pad l u
    exact ⟨w,x,h,k,z⟩
  obtain ⟨l,c⟩ := mark.mp y
  obtain ⟨w,x,k⟩ := continue_period h u c
  obtain ⟨q,_,f⟩ := least_exists w (show 0<p+m by omega)
  have kp : Shift w (p+m) p := fun i _ => k i
  have j : q∣p := (least_dvd f.1 f.2.1 f.2.2 (by omega)).mp kp
  have a : q=p := by
    have b := Nat.le_of_dvd h j
    by_contra e
    have t : q∈spec u m := by
      rw [←same_spec x]
      exact mark.mpr ⟨by omega,fun i r => f.2.1 i (by omega)⟩
    exact v q t f.1 (by omega) j
  exact ⟨w,x,by simpa [a] using f⟩

end Gaps
