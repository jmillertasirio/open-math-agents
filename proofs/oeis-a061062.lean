import OMAStatements.S_oeis_a061062

/-!
The claim fails at the prime `p = 20879`, as the statement's documentation says.

`P i c` is the product of `c` consecutive numbers from `i` on, together with the sum of the squares of its partial
products. So `(P 1 20879).2` is the sum of the squares of `0!, …, 20878!`. `T` computes `P` by halving the range, which
keeps the recursion shallow, and `L` says so. The kernel then checks that `20879` divides the sum.

The counterexample is the one of #7882; this proof of it is shorter.
-/

open OMA.S_oeis_a061062 Finset Nat

def P (i c : ℕ) := (i.ascFactorial c, ∑ k ∈ range c, i.ascFactorial k ^ 2)

def T : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, i, c => P i c
  | f + 1, i, c =>
    let a := T f i (c / 2)
    let b := T f (i + c / 2) (c - c / 2)
    (a.1 * b.1, a.2 + a.1 ^ 2 * b.2)

lemma L (f) : ∀ i c, T f i c = P i c :=
  f.rec (fun _ _ => rfl) fun f h i c => by
    have ⟨n, e⟩ := Nat.le.dest (c.div_le_self 2)
    simp only [T, h]
    generalize c / 2 = m at *
    subst e
    simp [P, sum_range_add, ← ascFactorial_mul_ascFactorial, mul_pow, mul_sum]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a061062.main) := fun h =>
  h 20879 (by norm_num) (by simp) (by
    simpa [L, P, a] using (by decide +kernel : 20879 ∣ (T 15 1 20879).2))
