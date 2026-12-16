import SmallSum

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Branching

/-- Simultaneous congruence for all test divisors. -/
def Similar (R n x : ℕ) := ∀ i, 0 < i → i ≤ R → n ≡ x [MOD i]

lemma Similar.plus {R n x : ℕ} (s : Similar R n x) (d : ℕ) :
    Similar R (n+d) (x+d) := fun _ pos le => (s _ pos le).add_right _

lemma Similar.minus {R n x d : ℕ} (s : Similar R n x) (lt : d ≤ n) (lt' : d ≤ x) :
    Similar R (n-d) (x-d) := fun _ pos le => (s _ pos le).sub_right lt lt'

def lacks (R x t : ℕ) := decide (t ≤ R ∧ Cert.bound x t < t)

/-- A deficit of small divisors persists at every sufficiently large
number with the same remainders. -/
lemma deficit {R n x t : ℕ} (s : Similar R n x) (ge : R ≤ n)
    (check : lacks R x t) : ¬ IsPractical n := by
  obtain ⟨le,short⟩ := of_decide_eq_true check
  intro pr
  have bound := Cert.necessary pr (le.trans ge)
  apply short.not_ge
  rw [Cert.bound_eq] at bound ⊢
  apply bound.trans_eq
  refine Finset.sum_congr rfl ?_
  intro i hi
  by_cases d : i = 0
  · simp [Cert.weight,d]
  have eq : n%i = x%i := s i (by omega) ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans le)
  simp only [Cert.weight,eq]

/-- The code specifies one side of each split and its failed amount. -/
def too_soon (R z D : ℕ) (codes : List ℕ) :=
  decide (codes.length = D) && (List.range D).all fun k =>
    let c := codes[k]?.getD 0
    lacks R (if c%2 = 0 then z+(k+1) else z+1-k) (c/2)

lemma late {R n z D : ℕ} {codes : List ℕ} (pr : IsPractical n)
    (ge : R+D ≤ n) (gz : D ≤ z) (s : Similar R n z) (ok : too_soon R z D codes) :
    n+D < h n := by
  obtain ⟨gt,px,_⟩ := step pr
  have pair : ∃ v, IsPractical v ∧ h n + v = 2*(n+1) := by
    have c : ∃ u, n < u ∧ IsPractical u ∧ ∃ v, IsPractical v ∧ u+v = 2*(n+1) :=
      ⟨2*n,by have := pr.1; omega,twice pr,2,two,by omega⟩
    exact (show n < h n ∧ IsPractical (h n) ∧ ∃ v, IsPractical v ∧ h n + v = 2*(n+1)
      from Nat.sInf_mem (s := {u | n < u ∧ IsPractical u ∧
        ∃ v, IsPractical v ∧ u+v = 2*(n+1)}) c).2.2
  obtain ⟨v,py,sum⟩ := pair
  by_contra! small
  let k := h n - n - 1
  have lt : k < D := by unfold k; omega
  have eq : h n = n+(k+1) := by unfold k; omega
  have e : v = n+1-k := by omega
  simp only [too_soon,Bool.and_eq_true] at ok
  have test := List.all_eq_true.mp ok.2 k (List.mem_range.mpr lt)
  split at test
  · rw [eq] at px
    exact deficit (s.plus (k+1)) (by omega) test px
  rw [e] at py
  exact deficit ((s.plus 1).minus (show k ≤ n+1 by omega) (by omega)) (by omega) test py

end Branching

end PracticalTree
