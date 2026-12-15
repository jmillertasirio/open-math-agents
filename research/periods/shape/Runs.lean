import Early

/-!
# Rank bounds from the gap rule

The gaps are nonincreasing. A switch to a strictly larger gap p in
front of q must be larger than the whole list after q as well. This
gives two bounds for the suffix left after some prefix is removed.
-/

namespace Gaps
namespace Rank

variable {l : List ℕ} {p q k j : ℕ}

theorem ordered (h : Legal (p::q::l)) : q ≤ p := by
  rcases (Gaps.grow h.1 h.2.1).mp h with a|a
  · rw [List.sum_cons] at a
    omega
  exact head_le a.1 h.2.1

theorem short_multiple (h : Legal (q::l)) (a : p ∈ cuts (q::l)) (e : p ≤ l.sum) :
    q ∣ p := by
  induction l generalizing q p with
  | nil =>
    rw [List.sum_nil] at e
    rw [Nat.eq_zero_of_le_zero e]
    exact dvd_zero _
  | cons r l ih =>
    rcases shift_in.mp a with rfl|⟨x,b,rfl⟩
    · exact dvd_zero _
    by_cases z : x = 0
    · rw [z,Nat.add_zero]
    have t := head_le b (Nat.pos_of_ne_zero z)
    have v := ordered h
    rw [List.sum_cons] at e
    have g := ih h.1 b (by omega)
    rcases (Gaps.grow h.1 h.2.1).mp h with u|⟨c,u⟩
    · rw [List.sum_cons] at u
      omega
    have d := ih h.1 c (by omega)
    have y := u.resolve_right (not_not.mpr d)
    rw [y]
    exact dvd_add (dvd_refl _) g

theorem switch (h : Legal (p::q::l)) (e : p ≠ q) : l.sum < p := by
  rcases (Gaps.grow h.1 h.2.1).mp h with a|⟨a,g⟩
  · rw [List.sum_cons] at a
    omega
  exact lt_of_not_ge (fun v => g.resolve_left e (short_multiple h.1 a v))

theorem upper (h : Legal (p::l)) : ∀ x ∈ l, x ≤ p := by
  induction l generalizing p with
  | nil => simp
  | cons q l ih =>
    intro x a
    rcases List.mem_cons.mp a with rfl|b
    · exact ordered h
    exact le_trans (ih h.1 _ b) (ordered h)

theorem bound (e : ∀ x ∈ l, x ≤ p) : l.sum ≤ l.length*p := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have a := e q (by simp)
    have b := ih (fun x u => e x (List.mem_cons_of_mem _ u))
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem legal_drop (h : Legal l) (k : ℕ) : Legal (l.drop k) := by
  induction k generalizing l with
  | zero => simpa
  | succ k ih =>
    cases l with
    | nil => exact h
    | cons p l => exact ih h.1

theorem fraction (h : Legal l) (k : ℕ) :
    l.length*(l.drop k).sum ≤ (l.length-k)*l.sum := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons p l =>
      have a := ih h.1
      have b : (l.drop k).sum ≤ (l.length-k)*p := by
        rw [← List.length_drop]
        exact bound (fun _ u => upper h _ (List.mem_of_mem_drop u))
      rw [List.length_cons,List.drop_succ_cons,List.sum_cons,Nat.succ_sub_succ_eq_sub,
        Nat.succ_mul,Nat.mul_add]
      omega

end Rank
end Gaps
