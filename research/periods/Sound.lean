import Check
import Count

/-!
# Soundness of the certificates for A005434

All lookups, weights and arithmetic are verified inside Lean. The theorem
`verified` connects a successful check to the original counts of sets of
periods of binary words, using the unrestricted recurrence in Count.lean.
-/

open OMA.MarkedBorders Finset OMA.S_oeis_a005434
namespace PeriodCertificate

def Rules (F : ℕ → Finset ℕ → ℤ) : Prop :=
    (F 0 ∅ = 1) ∧
      (∀ n B, F n (insert n B) = F n B) ∧
      (∀ n p B, 0 < p → 2*p ≤ n → (∀ b ∈ B, b ≤ n-p) →
        F n (insert (n-p) B) = F (n-p) (insert (n-2*p) B)) ∧
      (∀ n B, 0 < n → (∀ b ∈ B, 2*b < n) →
        F n B =
          (∑ m ∈ (range ((n+1)/2)).filter (fun m => ∀ b ∈ B, b ≤ m), F m B) +
          ∑ d ∈ Icc 1 (n/2), (∑ j ∈ Icc 1 (n/2/d), ArithmeticFunction.moebius j) *
            F (n-d) (insert (n-2*d) B))

def marks (b : ℕ) := b.bitIndices.toFinset

theorem marked {b k : ℕ} : k ∈ marks b ↔ b.testBit k = true := by
  rw [marks, List.mem_toFinset, Nat.mem_bitIndices]

@[simp] theorem marks_zero : marks 0 = ∅ := by
  ext k
  simp [marked]

theorem bound (b n : ℕ) : (∀ k ∈ marks b, k ≤ n) ↔ b.log2 ≤ n := by
  by_cases ne : b = 0
  · simp [ne]
  constructor
  · intro h
    exact h _ (marked.mpr (Nat.testBit_log2 ne))
  · intro h k hk
    by_contra! bad
    have lt : b < 2^k := (Nat.log2_lt ne).mp (by omega)
    have ht := marked.mp hk
    rw [Nat.testBit_lt_two_pow lt] at ht
    contradiction

theorem setMark (b p : ℕ) : marks (b ||| 2^p) = insert p (marks b) := by
  ext k
  simp only [marked,Nat.testBit_or,Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq,mem_insert]
  rw [or_comm,eq_comm (a := p)]

theorem popMark {b : ℕ} (hb : b ≠ 0) :
    marks b = insert b.log2 (marks (b % 2^b.log2)) := by
  ext k
  simp only [mem_insert, marked, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    have hk := (bound b b.log2).mpr le_rfl k (marked.mpr h)
    exact (eq_or_lt_of_le hk).imp_right fun lt => ⟨lt,h⟩
  · rintro (rfl | ⟨_,h⟩)
    · exact Nat.testBit_log2 hb
    · exact h

theorem total_sound {f : ℕ → Option ℤ} (g : ℕ → ℤ) {i l : ℕ}
    (h : ∀ n, i ≤ n → n < i+l → ∀ x, f n = some x → x = g n)
    {x : ℤ} (hx : total f i l = some x) :
    x = ∑ n ∈ Ico i (i+l), g n := by
  induction l generalizing x with
  | zero =>
    simp [total] at hx
    simp [hx]
  | succ l ih =>
    rw [Nat.add_succ, sum_Ico_succ_top (by omega)]
    rw [total] at hx
    cases e : total f i l with
    | none => simp [e] at hx
    | some u =>
      cases ef : f (i+l) with
      | none => simp [e,ef] at hx
      | some v =>
        have hu := ih (fun n lo hi => h n lo (by omega)) e
        have hv := h (i+l) (by omega) (by omega) v ef
        simp [e,ef,hu,hv] at hx
        exact hx.symm

def M (h : ℕ) : ℤ := ∑ j ∈ Icc 1 h, ArithmeticFunction.moebius j

theorem divsum (h : ℕ) (hh : 0 < h) :
    (∑ d ∈ Icc 1 h, M (h/d)) = 1 := by
  have hd : ∀ n > 0, (∑ i ∈ Nat.divisors n, if i = 1 then (1:ℤ) else 0) = 1 := by
    intro n hn
    rw [sum_ite_eq']
    simp [Nat.mem_divisors,hn.ne']
  have inv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => if i = 1 then (1:ℤ) else 0) (g := fun _ => 1)).mp hd
  have e := OMA.MarkedBorders.collect h (fun _ => 1)
  simp only [mul_one] at e
  unfold M
  rw [← e]
  calc
    _ = ∑ p ∈ Icc 1 h, if p = 1 then (1:ℤ) else 0 := by
      refine sum_congr rfl ?_
      intro p hp
      have z := inv p (mem_Icc.mp hp).1
      simp only [mul_one, Int.cast_id] at z
      rw [← z]
      exact (Nat.sum_divisorsAntidiagonal' (fun x _ => ArithmeticFunction.moebius x)).symm
    _ = 1 := by rw [sum_ite_eq']; simp [hh.ne']

theorem oneIco (h : ℕ) : Ico 1 (1+h) = Icc 1 h := by
  ext i
  simp only [mem_Ico,mem_Icc]
  omega

def GoodWeights (t : Table) (N : ℕ) := ∀ h, 0 < h → h ≤ N/2 → t.weight h = M h

theorem weights_sound {t : Table} {N : ℕ} (e : testWeights t N = true) :
    GoodWeights t N := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro hpos hle
    have test := (block_iff _ _ _).mp e h hpos (by omega)
    have sum := total_sound (fun j => t.weight (h/j))
      (fun j _ _ x => fun q => (Option.some.inj q).symm) (eq_of_beq test)
    rw [oneIco] at sum
    have one : 1 ∈ Icc 1 h := mem_Icc.mpr ⟨le_rfl,hpos⟩
    have eq := sum.symm.trans (divsum h hpos).symm
    rw [← add_sum_erase _ _ one, ← add_sum_erase _ (fun d => M (h/d)) one,
      Nat.div_one] at eq
    have rest : (∑ d ∈ (Icc 1 h).erase 1, t.weight (h/d)) =
        ∑ d ∈ (Icc 1 h).erase 1, M (h/d) := by
      refine sum_congr rfl ?_
      intro d hd
      obtain ⟨hn,hdi⟩ := mem_erase.mp hd
      obtain ⟨lo,hi⟩ := mem_Icc.mp hdi
      have lt := Nat.div_lt_self hpos (show 1 < d by omega)
      exact ih _ lt (Nat.div_pos hi lo) (by omega)
    rw [rest] at eq
    exact add_right_cancel eq

/-- Successful short-case lookups below the induction bound agree with F. -/
def CorrectBelow (t : Table) (F : ℕ → Finset ℕ → ℤ) (lim : ℕ) :=
    ∀ n b x, n < lim → b.log2 ≤ n → fetch t n b = some x → x = F n (marks b)

variable {F : ℕ → Finset ℕ → ℤ} {t : Table} {N : ℕ}

theorem read_sound (rules : Rules F) {lim : ℕ} (ok : CorrectBelow t F lim)
    {k n b : ℕ} {x : ℤ} (lt : n < lim) (hb : b.log2 ≤ n)
    (hx : read t k n b = some x) : x = F n (marks b) := by
  induction k generalizing n b with
  | zero => simp [read] at hx
  | succ k ih =>
    rw [read] at hx
    simp only [Bool.cond_eq_ite, Nat.beq_eq, Nat.ble_eq] at hx
    split at hx
    · rename_i h
      subst n
      have e : insert 0 (marks b) = insert 0 (∅ : Finset ℕ) := by
        ext j
        have := (bound b 0).mpr hb j
        simp only [mem_insert,notMem_empty,or_false]
        exact ⟨Or.rec id (fun hj => Nat.eq_zero_of_le_zero (this hj)), Or.inl⟩
      rw [← rules.2.1 0 _, e, rules.2.1, rules.1]
      exact (Option.some.inj hx).symm
    rename_i hn
    split at hx
    · exact ok n b x lt hb hx
    rename_i hlong
    have ne : b ≠ 0 := by
      rintro rfl
      rw [Nat.log2_zero] at hlong
      omega
    let m := b.log2
    let tail := b % 2^m
    have ht : ∀ j ∈ marks tail, j ≤ m := by
      have h := (bound b m).mpr le_rfl
      rw [popMark ne] at h
      exact fun j hj => h j (mem_insert_of_mem hj)
    have he : marks b = insert m (marks tail) := popMark ne
    rw [he]
    split at hx
    · rename_i e
      change m = n at e
      rw [e, rules.2.1]
      exact ih lt ((bound tail n).mp (e ▸ ht)) hx
    rename_i hne
    let p := n-m
    have hp : 0 < p := by unfold p m; omega
    have hp2 : 2*p ≤ n := by unfold p m; omega
    have emp : n-p = m := by unfold p m; omega
    split at hx
    · rename_i small
      have hs := (bound tail p).mpr small
      have e := OMA.MarkedBorders.jump F rules.2.2.1 p hp (marks tail) hs n (by omega)
      rw [emp] at e
      rw [e, ← setMark]
      have hm := Nat.mod_lt n hp
      apply ih (n := p+n%p) (b := tail ||| 2^(n%p)) (by omega) _ hx
      rw [← bound, setMark]
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · omega
      · have := hs j h
        omega
    · have e := rules.2.2.1 n p (marks tail) hp hp2 (emp.symm ▸ ht)
      rw [emp] at e
      rw [e, ← setMark]
      apply ih (n := m) (b := tail ||| 2^(n-2*p)) (by omega) _ hx
      rw [← bound, setMark]
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · omega
      · exact ht j h

theorem term_sound (rules : Rules F) (w : GoodWeights t N)
    {n b d : ℕ} {x : ℤ} (ok : CorrectBelow t F n)
    (hn : n ≤ N) (hb : 2*b.log2 < n) (hd : 1 ≤ d) (hle : d ≤ n/2)
    (hx : term t n b d = some x) :
    x = M (n/2/d) * F (n-d) (insert (n-2*d) (marks b)) := by
  have hw := w (n/2/d) (Nat.div_pos hle hd)
    ((Nat.div_le_self _ _).trans (by omega))
  unfold term at hx
  dsimp only at hx
  rw [hw] at hx
  split at hx
  · rename_i h
    rw [h,zero_mul]
    exact (Option.some.inj hx).symm
  · cases e : get t (n-d) (b ||| 2^(n-2*d)) with
    | none => simp [e] at hx
    | some y =>
      have key : (b ||| 2^(n-2*d)).log2 ≤ n-d := by
        rw [← bound, setMark]
        intro j hj
        rcases mem_insert.mp hj with rfl|h
        · omega
        · have := (bound b b.log2).mpr le_rfl j h
          omega
      have hy := read_sound rules ok (n := n-d) (by omega) key e
      rw [setMark] at hy
      simp [e,hy] at hx
      exact hx.symm

theorem recompute_sound (rules : Rules F) (w : GoodWeights t N)
    {n b : ℕ} {x : ℤ} (ok : CorrectBelow t F n) (hn : n ≤ N)
    (hb : 2*b.log2 < n) (hx : recompute t n b = some x) :
    x = F n (marks b) := by
  have hs : ∀ j ∈ marks b, 2*j < n := by
    intro j hj
    have := (bound b b.log2).mpr le_rfl j hj
    omega
  have he : (range ((n+1)/2)).filter (fun m => ∀ j ∈ marks b, j ≤ m) =
      Ico b.log2 (b.log2 + ((n+1)/2 - b.log2)) := by
    ext j
    simp only [mem_filter,mem_range,bound,mem_Ico]
    omega
  rw [rules.2.2.2 n _ (by omega) hs, he, ← oneIco]
  unfold recompute at hx
  dsimp only at hx
  split at hx
  · rename_i y z yval zval
    have hy := total_sound (fun m => F m (marks b))
      (fun m hm hl _ e => read_sound rules ok (n := m) (by omega) hm e) yval
    have hz := total_sound
      (fun d => M (n/2/d) * F (n-d) (insert (n-2*d) (marks b)))
      (fun d hd hl _ e => term_sound rules w ok hn hb hd (by omega) e) zval
    exact (Option.some.inj hx).symm.trans (congrArg₂ (· + ·) hy hz)
  · contradiction

/-- There is no assumption about how the table is indexed or produced.
A successful lookup always refers to a tested row and position. -/
theorem fetch_sound (rules : Rules F) (w : GoodWeights t N)
    (tests : rows t N 0 t.size = true) (n b : ℕ) (x : ℤ)
    (hx : fetch t n b = some x) : x = F n (marks b) := by
  induction n using Nat.strong_induction_on generalizing b x with
  | h n ih =>
    have ok : CorrectBelow t F n := fun m c y lt _ hy => ih _ lt c y hy
    unfold fetch at hx
    simp only [Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, and_assoc] at hx
    split at hx
    · rename_i e
      obtain ⟨hi,hb,lo,up⟩ := e
      have test : testRow t N (t.index b) = true :=
        (block_iff _ _ _).mp tests _ (Nat.zero_le _) (by simpa using hi)
      unfold testRow at test
      dsimp only at test
      rw [Bool.and_eq_true,decide_eq_true_eq,hb] at test
      have he := eq_of_beq ((block_iff _ _ _).mp test.2 n lo up)
      have eq := recompute_sound rules w ok (n := n) (b := b)
        (by omega) (by unfold first at lo; omega) he
      exact (Option.some.inj hx).symm.trans eq
    · contradiction

theorem get_sound (rules : Rules F) (w : GoodWeights t N)
    (tests : rows t N 0 t.size = true) {n b : ℕ} {x : ℤ}
    (hb : b.log2 ≤ n) (hx : get t n b = some x) : x = F n (marks b) := by
  exact read_sound rules (lim := n+1)
    (fun m c y _ _ => fetch_sound rules w tests m c y) (by omega) hb hx

theorem count (w : testWeights t N = true) (tests : rows t N 0 t.size = true)
    {n : ℕ} {x : ℤ} (hx : get t n 0 = some x) : x = a n := by
  obtain ⟨F,ha,rules⟩ := OMA.MarkedBorders.grouped
  simpa [ha] using get_sound rules (weights_sound w) tests (by simp) hx

/-- The end-to-end result refers to the original definition of A005434.
There are no hypotheses on the output of any program outside Lean. -/
theorem verified (w : testWeights t N = true) (tests : rows t N 0 t.size = true)
    {limit : ℕ} (growths : block (growth t) 1 limit = true) :
    ∀ n : ℕ, 1 ≤ n → n ≤ limit →
      (a (n+1) : ℤ) - a n < (a (n+13) : ℤ) - a (n+12) := by
  intro n lo hi
  have test := (block_iff _ _ _).mp growths n lo (by omega)
  unfold growth at test
  split at test
  · rename_i _ _ _ _ ea eb ec ed
    exact (count w tests ea) ▸ (count w tests eb) ▸ (count w tests ec) ▸
      (count w tests ed) ▸ of_decide_eq_true test
  · contradiction

end PeriodCertificate
