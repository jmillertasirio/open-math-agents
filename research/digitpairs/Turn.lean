import Word

namespace DigitPairs

/-- The upper end of [0,W] represents a string of nines. It cannot occur
after rotation unless the original word was already all nines. -/
theorem turn_division {W n m d : ℕ} (hw : 0 < W) (hw9 : W%10 = 9)
    (hn : n < W) (hm : m ≤ W) (hl : m%10 = d)
    (he : 10*n = m + W*d) : 10*n/W = d ∧ 10*n%W = m ∧ m < W := by
  have h : m < W := by
    by_contra! hf
    have heq : m = W := by omega
    rw [heq,hw9] at hl
    rw [←hl] at he
    omega
  obtain ⟨ha,hb⟩ := (Nat.div_mod_unique hw).mpr ⟨he.symm,h⟩
  exact ⟨ha,hb,h⟩

def ringRead (f : Digit → Digit → ℕ) (s : List Digit) :=
  readEdges f (s.headD 0) s

theorem ring_turn (f : Digit → Digit → ℕ)
    (a : Digit) (u : List Digit) :
    10*ringRead f (u ++ [a]) = ringRead f (a::u) + base (a::u)*f a (u.headD a) := by
  unfold ringRead base
  simp only [head_append, List.headD_cons, List.headD_nil, read_append, readEdges, mul_zero, add_zero,
    List.length_cons, pow_succ']
  have h : 0 < 10*10^u.length := by positivity
  have he := congrArg (· * f a (u.headD a)) (Nat.sub_add_cancel h)
  linear_combination -he

theorem ring_step (f : Digit → Digit → ℕ)
    (hf : ∀ a b, f a b < 10) (hb : ∀ s, ringRead f s ≤ base s)
    (a : Digit) (u : List Digit)
    (hn : ringRead f (u ++ [a]) < base (a::u)) :
    10*ringRead f (u ++ [a])/base (a::u) = f a (u.headD a) ∧
    10*ringRead f (u ++ [a])%base (a::u) = ringRead f (a::u) ∧
    ringRead f (a::u) < base (a::u) := by
  refine turn_division (base_properties a u).1 (base_properties a u).2.1
    hn (hb _) ?_ (ring_turn f a u)
  unfold ringRead
  rw [List.headD_cons, readEdges, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf _ _)]

theorem ring_value (s : List Digit) : ringRead (fun a _ => a.val) s = value s :=
  value_read _ _

def State (W X Y : ℕ) : Prop :=
  ∃ b : Digit, ∃ v : List Digit, W = base (b::v) ∧
    X = value (b::v) ∧ Y = cycleDiff (b::v) ∧ X < W ∧ Y < W

theorem State.next {W X Y : ℕ} (h : State W X Y) :
    State W (10*X%W) (10*Y%W) ∧ 10*X/W < 10 ∧ 10*X%W%10 = 10*X/W ∧
      10*Y/W = (10*X/W - X%10) + (X%10 - 10*X/W) := by
  obtain ⟨b,v,rfl,rfl,rfl,hx,hy⟩ := h
  obtain ⟨u,a,he⟩ : ∃ u : List Digit, ∃ a, b::v = u ++ [a] :=
    ⟨_,_, (List.dropLast_append_getLast (List.cons_ne_nil b v)).symm⟩
  have hw : base (u ++ [a]) = base (a::u) := by simp [base]
  have h0 : value (b::v)%10 = (u.headD a).val := by
    have h1 : b = u.headD a := by
      simpa only [head_append, List.headD_cons] using congrArg (fun s => s.headD 0) he
    rw [value_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt,h1]
  rw [he, hw] at hx hy ⊢
  rw [he] at h0
  have hi := ring_step (fun a _ => a.val) (fun x _ => x.isLt)
    (fun s => by rw [ring_value]; exact value_bound s) a u (by rw [ring_value]; exact hx)
  simp only [ring_value] at hi
  have hd := ring_step edgeDifference digit_diff (fun s => edge_bound _ _) a u hy
  change 10*cycleDiff (u ++ [a])/base (a::u) = edgeDifference a (u.headD a) ∧
    10*cycleDiff (u ++ [a])%base (a::u) = cycleDiff (a::u) ∧
    cycleDiff (a::u) < base (a::u) at hd
  refine ⟨⟨a,u,rfl,hi.2.1,hd.2.1,?_,?_⟩,?_,?_,?_⟩
  · rw [hi.2.1]; exact hi.2.2
  · rw [hd.2.1]; exact hd.2.2
  · rw [hi.1]; exact a.isLt
  · rw [hi.2.1, hi.1, value_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
  · rw [hi.1,hd.1,h0]
    unfold edgeDifference
    omega

end DigitPairs
