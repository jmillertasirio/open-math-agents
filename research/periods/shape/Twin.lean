import Family

/-!
# Varying the free gaps

In two lists with the same instructions each new gap is either larger
than the remaining total, or a sum of the same number of following
gaps. Realizability is invariant under all positive choices for the
excesses of the free gaps.
-/

namespace Gaps

variable {l k r t : List ℕ} {p q i j a b : ℕ}

def part (l : List ℕ) (i : ℕ) := (l.take i).sum

theorem part_zero (l : List ℕ) : part l 0 = 0 := by simp [part]

theorem part_succ (l : List ℕ) (i p : ℕ) :
    part (p::l) (i+1)=p+part l i := by simp [part]

theorem part_le (l : List ℕ) (i : ℕ) : part l i≤ l.sum := by
  have := List.sum_take_add_sum_drop l i
  unfold part
  omega

theorem part_pos (h : Positive l) (u : 0< i) (e : i≤ l.length) : 0< part l i := by
  cases i with
  | zero => omega
  | succ i =>
    cases l with
    | nil => simp at e
    | cons p l =>
      rw [part_succ]
      have := (positive_cons.mp h).1
      omega

theorem part_strict (h : Positive l) (v : i< j) (e : j≤ l.length) : part l i< part l j := by
  induction l generalizing i j with
  | nil => simp at e;omega
  | cons p l ih =>
    cases i with
    | zero =>
      rw [part_zero]
      exact part_pos h v e
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.length_cons] at e
        rw [part_succ,part_succ]
        exact Nat.add_lt_add_left (ih (positive_cons.mp h).2 (by omega) (by omega)) _

theorem part_same (h : Positive l) (v : i≤ l.length) (e : j≤ l.length) :
    part l i=part l j ↔ i=j := by
  rcases lt_trichotomy i j with f|rfl|f
  · exact iff_of_false (part_strict h f e).ne f.ne
  · exact iff_of_true rfl rfl
  exact iff_of_false (part_strict h f v).ne' f.ne'

theorem part_mem (l : List ℕ) (i : ℕ) : part l i∈cuts l := by
  induction l generalizing i with
  | nil => simp [part,cuts]
  | cons p l ih =>
    cases i with
    | zero => rw [part_zero]; exact zero_cut _
    | succ i => exact shift_in.mpr (.inr ⟨_,ih i,(part_succ l i p).symm⟩)

theorem mem_part (e : p∈cuts l) : ∃ i, i≤ l.length ∧ part l i=p := by
  induction l generalizing p with
  | nil =>
    simp [cuts] at e
    exact ⟨0,le_rfl,(part_zero _).trans e.symm⟩
  | cons q l ih =>
    rcases shift_in.mp e with rfl|⟨d,h,rfl⟩
    · exact ⟨0,Nat.zero_le _,part_zero _⟩
    obtain ⟨i,b,t⟩ := ih h
    exact ⟨i+1,Nat.succ_le_succ b,by rw [part_succ,t]⟩

/-- Replacing the excesses of free gaps and keeping all copying instructions. -/
inductive Twin : List ℕ → List ℕ → Prop
  | nil : Twin [] []
  | fresh {l k : List ℕ} {p q : ℕ} (s : Twin l k) (x : l.sum< p) (y : k.sum< q) :
      Twin (p::l) (q::k)
  | copy {l k : List ℕ} {i : ℕ} (s : Twin l k) (x : 0< i) (y : i≤ l.length) :
      Twin (part l i::l) (part k i::k)

theorem Twin.len (s : Twin l k) : l.length=k.length := by
  induction s with
  | nil => rfl
  | fresh _ _ _ ih | copy _ _ _ ih => simp [ih]

theorem Twin.pos (s : Twin l k) : Positive l ∧ Positive k := by
  induction s with
  | nil => simp [Positive]
  | fresh _ _ _ ih =>
    rw [positive_cons,positive_cons]
    exact ⟨⟨by omega,ih.1⟩,⟨by omega,ih.2⟩⟩
  | copy s x y ih =>
    rw [positive_cons,positive_cons]
    exact ⟨⟨part_pos ih.1 x y,ih.1⟩,⟨part_pos ih.2 x (s.len ▸ y),ih.2⟩⟩

theorem Twin.tail (s : Twin (p::l) (q::k)) : Twin l k := by
  cases s <;> assumption

theorem Twin.matching (s : Twin (p::l) (q::k)) (e : j≤ l.length) :
    p=part l j ↔ q=part k j := by
  cases s with
  | fresh t a b =>
    exact iff_of_false (ne_of_gt (lt_of_le_of_lt (part_le _ _) a))
      (ne_of_gt (lt_of_le_of_lt (part_le _ _) b))
  | copy t x y =>
    rw [part_same t.pos.1 y e,part_same t.pos.2 (t.len ▸ y) (t.len ▸ e)]

theorem Twin.adjacent (s : Twin (p::a::l) (q::b::k)) : p=a ↔ q=b := by
  simpa [part] using s.matching (j:=1) (by simp)

theorem larger (v : Legal (p::q::l)) (u : p≠q) : (q::l).sum < 2*p := by
  have t := v.1
  have h := v.2.1
  have r := t.2.1
  rcases (grow t h).mp v with a|⟨a,b⟩
  · omega
  have m := head_le a h
  obtain ⟨w,z⟩ := realize t
  have f := (least_of_cuts r z).1
  have d := b.resolve_left u
  rw [←z] at a
  by_contra! g
  exact d ((least_dvd f.1 f.2.1 f.2.2 g).mp (mark.mp a).2)

theorem small_dvd {x : ℕ} (_e : 0< p) (h : x< 2*p) : p∣x ↔ x=0 ∨ p=x := by
  refine ⟨?_,fun g => g.elim (fun z => z.symm ▸ dvd_zero p) (fun u => u ▸ dvd_refl p)⟩
  rintro ⟨r,rfl⟩
  have j : r< 2 := by
    by_contra! w
    have := Nat.mul_le_mul_left p w
    omega
  interval_cases r <;> simp

theorem Twin.multiples (s : Twin (p::l) (q::k))
    (a : Legal (p::l)) (b : Legal (q::k)) (d : i≤ (p::l).length) :
    p∣part (p::l) i ↔ q∣part (q::k) i := by
  induction i generalizing l k p q with
  | zero => simp [part]
  | succ i ih =>
    simp only [List.length_cons, Nat.succ_le_succ_iff] at d
    rw [part_succ,part_succ,Nat.dvd_add_right (dvd_refl p),Nat.dvd_add_right (dvd_refl q)]
    have e := s.tail.len
    cases l with
    | nil =>
      have : k=[] := List.length_eq_zero_iff.mp (by simpa using e.symm)
      subst k
      simp [part]
    | cons m l =>
      cases k with
      | nil => simp at e
      | cons n k =>
        by_cases u : p= m
        · have j := s.adjacent.mp u
          rw [u,j]
          exact ih s.tail a.1 b.1 d
        have y := mt s.adjacent.mpr u
        rw [small_dvd a.2.1 (lt_of_le_of_lt (part_le _ _) (larger a u)),
          small_dvd b.2.1 (lt_of_le_of_lt (part_le _ _) (larger b y)),s.matching d]
        cases i with
        | zero => simp [part]
        | succ i =>
          simp only [(part_pos s.tail.pos.1 (Nat.succ_pos i) d).ne',
            (part_pos s.tail.pos.2 (Nat.succ_pos i) (e ▸ d)).ne']

theorem Twin.legal (s : Twin l k) : Legal l ↔ Legal k := by
  induction s with
  | nil => rfl
  | @fresh l k p q s a b ih =>
    simp [Legal,Possible,a,b,show 0< p by omega,show 0< q by omega,ih]
  | @copy l k i s x y ih =>
    have e := s.len
    have z := s.pos
    cases l with
    | nil => simp at y;omega
    | cons p l =>
      cases k with
      | nil => simp at e
      | cons q k =>
        by_cases a : Legal (p::l)
        · have b := ih.mp a
          have w := s.multiples a b y
          have t := (Twin.copy s x y).adjacent
          rw [grow a (part_pos z.1 x y),grow b (part_pos z.2 x (e ▸ y))]
          simp only [not_lt.mpr (part_le _ _),false_or,part_mem,true_and,w,t]
        exact iff_of_false (fun h => a h.1) (fun h => a (ih.mpr h.1))

end Gaps
