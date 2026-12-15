import Fibonacci

/-!
# Counting pairs of gaps from different runs

A run is a maximal constant block. Record the block sizes in their
original order. At the boundary with the next block the gap exceeds
the length left after one further gap. In particular each copy pays
at least the number of gaps in all subsequent blocks.
-/

namespace Gaps
namespace Tall

inductive Sizes : List ℕ → List ℕ → Prop where
  | nil : Sizes [] []
  | more {p k : ℕ} {l z : List ℕ} (positive : 0 < k)
      (boundary : Rank.Single p l) (rest : Sizes l z) :
      Sizes (List.replicate k p ++ l) (k::z)

variable {p q k j : ℕ} {l r z u : List ℕ}

theorem first (h : Sizes (p::l) z) :
    ∃ j r u, z = (j+1)::u ∧ l = List.replicate j p ++ r ∧
      Rank.Single p r ∧ Sizes r u := by
  generalize e : p::l = w at h
  cases h with
  | nil => contradiction
  | @more q k r u a b c =>
    cases k with
    | zero => omega
    | succ j =>
      rw [List.replicate_succ,List.cons_append] at e
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨_,_,_,rfl,rfl,b,c⟩

theorem exists_sizes (l : List ℕ) : ∃ z, Sizes l z := by
  induction l with
  | nil => exact ⟨_,Sizes.nil⟩
  | cons p l ih =>
    obtain ⟨z,c⟩ := ih
    by_cases b : Rank.Single p l
    · exact ⟨1::z, by simpa using Sizes.more (by decide : 0 < 1) b c⟩
    cases l with
    | nil => exact (b trivial).elim
    | cons q l =>
      have v : p = q := Classical.byContradiction b
      subst q
      obtain ⟨j,r,u,rfl,rfl,a,c⟩ := first c
      exact ⟨(j+2)::u, by
        simpa only [List.replicate_succ,List.cons_append] using
          Sizes.more (by omega : 0 < j+2) a c⟩

theorem unique_cut (a : Rank.Single p l) (b : Rank.Single p r)
    (e : List.replicate k p ++ l = List.replicate j p ++ r) :
    k = j ∧ l = r := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simpa using e
    | succ j =>
      simp only [List.replicate_zero,List.nil_append,List.replicate_succ,List.cons_append] at e
      subst l
      exact (a rfl).elim
  | succ k ih =>
    cases j with
    | zero =>
      simp only [List.replicate_zero,List.nil_append,List.replicate_succ,List.cons_append] at e
      subst r
      exact (b rfl).elim
    | succ j =>
      rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append] at e
      exact ⟨congrArg Nat.succ (ih (List.cons.inj e).2).1,(ih (List.cons.inj e).2).2⟩

theorem sizes_unique (a : Sizes l z) (b : Sizes l u) : z = u := by
  induction a generalizing u with
  | nil =>
    obtain _|k := u
    · rfl
    have s : ∀ w v, Sizes w v → w = [] → v = [] := by
      rintro w v (_|@⟨p,j,r,t,d,_,_⟩) e
      · rfl
      have y := congrArg List.length e
      simp at y
      omega
    exact (s _ _ b rfl).symm
  | @more p k l z d s a ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [List.replicate_succ,List.cons_append] at b
      obtain ⟨j,r,v,rfl,e,f,c⟩ := first b
      obtain ⟨rfl,rfl⟩ := unique_cut s f e
      rw [ih c]

theorem height (v : Sizes l z) : z.sum = l.length := by
  induction v with
  | nil => rfl
  | more _ _ _ ih => simp [ih]

def pairs : List ℕ → ℕ
  | [] => 0
  | k::u => k*u.sum + pairs u

theorem copies (a : 0 < k) (h : Legal (List.replicate k p ++ l)) :
    Legal (p::l) := by
  have t := Rank.legal_drop h (k-1)
  have e : k-(k-1) = 1 := by omega
  simpa [List.drop_append,List.drop_replicate,e,Nat.sub_eq_zero_of_le
    (show k-1 ≤ k by omega)] using t

theorem switch_height (h : Legal (p::l)) (a : Rank.Single p l) : l.length ≤ p := by
  cases l with
  | nil => simp
  | cons q l =>
    have s := Rank.switch h a
    have t := Script.gap_limit h.1.1
    rw [List.length_cons]
    omega

theorem pair_bound (v : Sizes l z) (h : Legal l) : pairs z ≤ l.sum := by
  induction v with
  | nil => exact Nat.le_refl _
  | @more p k l z d s a ih =>
    have g := copies d h
    rw [pairs,height a,List.sum_append,List.sum_replicate,smul_eq_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (switch_height g s)) (ih g.1)

end Tall
end Gaps
