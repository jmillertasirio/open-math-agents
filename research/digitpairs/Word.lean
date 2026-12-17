import Den

namespace DigitPairs

@[simp] theorem value_nil : value [] = 0 := rfl

theorem value_read (s : List Digit) (d : Digit) :
    readEdges (fun x _ => x.val) d s = value s :=
  (read_digits s d).trans (read_digits s 0).symm

@[simp] theorem value_cons (b : Digit) (s : List Digit) :
    value (b::s) = b.val + 10*value s := rfl

theorem digit_diff (a b : Digit) : edgeDifference a b < 10 := by
  unfold edgeDifference
  omega

theorem value_bound (s : List Digit) : value s ≤ base s := by
  induction s with
  | nil => decide
  | cons d s ih =>
    unfold base at ih ⊢
    rw [value_cons, List.length_cons, pow_succ]
    have : 0 < 10^s.length := by positivity
    omega

theorem edge_bound (d : Digit) (s : List Digit) :
    readEdges edgeDifference d s ≤ base s := by
  induction s with
  | nil => simp [readEdges,base]
  | cons a s ih =>
    unfold base at ih ⊢
    rw [readEdges, List.length_cons, pow_succ]
    have h : 0 < 10^s.length := by positivity
    have h' := digit_diff a (s.headD d)
    omega

theorem nine_sum (d : Digit) (s : List Digit)
    (hn : readEdges edgeDifference d s = base s) :
    11*value s + 10^s.length * d.val + 10 = 10*10^s.length + (s.headD d).val := by
  induction s with
  | nil => simp; omega
  | cons a s ih =>
    have hi := edge_bound d s
    have hd := digit_diff a (s.headD d)
    have h : 0 < 10^s.length := by positivity
    unfold base at hi hn
    rw [readEdges, List.length_cons, pow_succ] at hn
    have ht := ih (by unfold base; omega)
    have he : edgeDifference a (s.headD d) = 9 := by omega
    have hg : a.val + (s.headD d).val = 9 := by unfold edgeDifference at he; omega
    simp only [value_cons, List.headD_cons, List.length_cons, pow_succ']
    rw [mul_assoc (10 : ℕ) (10^s.length) d.val]
    omega

theorem all_same (d : Digit) (s : List Digit)
    (he : 9*value s+d.val = 10^s.length*d.val) :
    s.headD d = d ∧ readEdges edgeDifference d s = 0 := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a s ih =>
    rw [value_cons, List.length_cons, pow_succ', Nat.mul_assoc 10 (10^s.length)] at he
    have ha : a.val ≡ d.val [MOD 10] := by
      unfold Nat.ModEq
      omega
    have hae : a = d := by
      unfold Nat.ModEq at ha
      rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt d.isLt] at ha
      exact Fin.ext ha
    subst a
    obtain ⟨hh,hg⟩ := ih (by omega)
    exact ⟨rfl, by rw [readEdges,hh,hg]; simp [edgeDifference]⟩

theorem constant_cycle {b : Digit} {v : List Digit} (hd : base (b::v) ∣ 9*value (b::v)) :
    9*value (b::v) = base (b::v)*b.val ∧ cycleDiff (b::v) = 0 := by
  have hw := (base_properties b v).1
  have hb := value_bound (b::v)
  obtain ⟨z,hz⟩ := hd
  have h9 : z ≤ 9 := by
    apply Nat.le_of_mul_le_mul_left _ hw
    rw [← hz, Nat.mul_comm _ 9]
    omega
  let d : Digit := ⟨z,by omega⟩
  have hh : 9*value (b::v)+d.val = 10^(b::v).length*d.val := by
    rw [hz, ← Nat.succ_mul]
    unfold base
    dsimp [d]
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
  obtain ⟨he,hc⟩ := all_same d (b::v) hh
  change b = d at he
  constructor
  · rw [hz,he]
  · unfold cycleDiff
    simpa only [List.headD_cons, he] using hc

end DigitPairs
