import OMAReductions.R_OeisA253187_conjecture_2_R2_H2_R1

/-!
# Finite verification for mixed polygonal sums

Shift bit masks across the intervals between consecutive polygonal numbers.
The two static indices allow one second polygonal number and either sign of
the last generalized polygonal number.
-/

namespace PolygonCheck

theorem jump (k x : ℕ) :
    Nat.polygonalNumber k (x+1)=Nat.polygonalNumber k x+((k-2)*x+1) := by
  have h (x : ℕ) : 2*Nat.polygonalNumber k x=(k-2)*x*(x-1)+2*x := by
    unfold Nat.polygonalNumber
    rw [mul_add,Nat.mul_div_cancel']
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Nat.even_mul_pred_self x)) _
  have h₁ := h (x+1)
  have h₂ := h x
  have he : (k-2)*(x+1)*(x+1-1)=(k-2)*x*(x-1)+2*((k-2)*x) := by
    cases x <;> simp only [Nat.add_sub_cancel,Nat.zero_sub] <;> ring
  omega

theorem mono (k : ℕ) : Monotone (Nat.polygonalNumber k) :=
  monotone_nat_of_le_succ (fun x => by rw [jump];omega)

/-- Each set bit has a witness. Cutting off the high bits at any stage is sound. -/
theorem sweep {k m b s i x j d : ℕ} :
    let W := Nat.polygonalNumber k
    let Y := fun y : ℕ => Nat.generalizedPolygonalNumber k (-(y:ℤ))
    let Z := Nat.generalizedPolygonalNumber m
    let gap := fun y : ℕ => (k-2)*y+1
    let low := fun r : ℕ => (1 <<< r)-1
    let T : ℕ → ℕ := Nat.rec 0 (fun l t => t ||| (1 <<< Y l))
    let P : ℕ → ℕ := Nat.rec 0 (fun l t =>
      t ||| ((T (x+1) <<< Z l) ||| (T (x+1) <<< Z (-(l:ℤ)))))
    let A := P (j+1) &&& low d
    let B : ℕ → ℕ := Nat.rec A (fun r t => A ||| (t >>> gap (b+r)))
    let ok : ℕ → Bool := Nat.rec true (fun r h =>
      let w := low (gap (b+r))
      (decide (r<s) || (w &&& B r) == w) && h)
    ok i → ∀ n : ℕ, W (b+s)≤n → n<W (b+i) →
      ∃ x y : ℕ, ∃ z : ℤ, W x + Y y + Z z=n := by
  intro W Y Z gap low T P A B ok
  have ht (l n : ℕ) (h : (T l).testBit n) : ∃ y : ℕ, Y y=n := by
    induction l with
    | zero => change Nat.testBit 0 n at h;simp at h
    | succ l ih =>
      rw [show T (l+1)=T l ||| (1 <<< Y l) from rfl,
        Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨l,by omega⟩
  have hz (z : ℤ) (n : ℕ) (h : (T (x+1) <<< Z z).testBit n) :
      ∃ y : ℕ, ∃ v : ℤ, Y y+Z v=n := by
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨y,hy⟩ := ht (x+1) (n-Z z) h.2
    exact ⟨y,z,by omega⟩
  have hP (l n : ℕ) (h : (P l).testBit n) : ∃ y : ℕ, ∃ v : ℤ, Y y+Z v=n := by
    induction l with
    | zero => change Nat.testBit 0 n at h;simp at h
    | succ l ih =>
      rw [show P (l+1)=P l ||| ((T (x+1) <<< Z l) ||| (T (x+1) <<< Z (-(l:ℤ)))) from rfl,
        Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true] at h
      rcases h with h|h|h
      · exact ih h
      · exact hz l n h
      · exact hz (-(l:ℤ)) n h
  have ha {n : ℕ} (h : A.testBit n) (t : ℕ) :
      ∃ u y : ℕ, ∃ v : ℤ, W u+Y y+Z v=W t+n := by
    rw [show A=P (j+1) &&& low d from rfl,Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨y,z,he⟩ := hP (j+1) n h.1
    exact ⟨t,y,z,by omega⟩
  have step (t : ℕ) : W (t+1)=W t+gap t := jump k t
  have hB {l n : ℕ} (h : (B l).testBit n) :
      ∃ u y : ℕ, ∃ v : ℤ, W u+Y y+Z v=W (b+l)+n := by
    induction l generalizing n with
    | zero => exact ha h b
    | succ l ih =>
      rw [show B (l+1)=A ||| (B l >>> gap (b+l)) from rfl,
        Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
      rcases h with h|h
      · exact ha h _
      obtain ⟨t,y,z,e⟩ := ih h
      exact ⟨t,y,z,by rw [← Nat.add_assoc b l 1,step];omega⟩
  have hm : Monotone W := mono k
  intro hc
  induction i with
  | zero =>
    intro n hn he
    have := hm (show b+0≤b+s by omega)
    omega
  | succ i ih =>
    rw [show ok (i+1)=((decide (i<s) ||
        (low (gap (b+i)) &&& B i) == low (gap (b+i))) && ok i)
        from rfl,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    intro n hn he
    by_cases hi : n<W (b+i)
    · exact ih hc.2 n hn hi
    have hs : ¬i<s := by
      intro g
      have := hm (show b+(i+1)≤b+s by omega)
      omega
    let r := n-W (b+i)
    have hr : r < gap (b+i) := by
      rw [← Nat.add_assoc b i 1,step] at he
      unfold r
      omega
    have low_bit : (low (gap (b+i))).testBit r = true := by
      rw [show low (gap (b+i))=(1 <<< gap (b+i))-1 from rfl,
        Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hr
    have eq := congrArg (fun u : ℕ => u.testBit r) (hc.1.resolve_left hs)
    simp only [Nat.testBit_and,low_bit,Bool.true_and] at eq
    obtain ⟨t,y,z,e⟩ := hB eq
    exact ⟨t,y,z,by rw [e];unfold r;omega⟩

end PolygonCheck
