import Dominant

/-!
# A unique distinguished run

At scale K, a list of length below K² has at most one run of K or
more copies. Removing runs before this one preserves the family.
-/

namespace Gaps
namespace Tall

variable {K k p n : ℕ} {l z : List ℕ}

theorem peak_sum (z : List ℕ) : peak z ≤ z.sum := by
  induction z with
  | nil => exact Nat.le_refl _
  | cons k z ih => rw [peak,List.sum_cons];omega

theorem absent (h : peak z < K) :
    z.filter (fun x => decide (K ≤ x)) = [] := by
  induction z with
  | nil => rfl
  | cons k z ih =>
    rw [peak] at h
    simp [show ¬K ≤ k by omega,ih (by omega)]

theorem solitary (h : K ≤ peak z) (a : pairs z < K*K) :
    z.filter (fun x => decide (K ≤ x)) = [peak z] := by
  induction z with
  | nil =>
    rw [peak] at h
    rw [Nat.eq_zero_of_le_zero h] at a
    omega
  | cons k z ih =>
    rw [pairs] at a
    rw [peak] at h ⊢
    by_cases b : K ≤ k
    · have d : peak z < K := by
        have c := peak_sum z
        by_contra! e
        have f := Nat.mul_le_mul b (show K ≤ z.sum by omega)
        omega
      simp [b,absent d,max_eq_left (show peak z ≤ k by omega)]
    have c : K ≤ peak z := by omega
    simp [b,ih c (by omega),max_eq_right (show k ≤ peak z by omega)]

/-- The marked run lies in the stated dyadic interval and the total
height is capped. The length cutoff will be imposed separately. -/
def Marked (K : ℕ) (l : List ℕ) : Prop :=
  l.length ≤ 3*K ∧ ∃ z, Sizes l z ∧ K ≤ peak z ∧ peak z < 2*K

theorem distinguished (h : Legal l) (u : l.sum ≤ n)
    (t : 64*n ≤ l.length*l.length) (e : 2^96 ≤ n) :
    ∃ i : ℕ, 50 ≤ i ∧ 4*n < 2^i*2^i ∧ Marked (2^i) l := by
  obtain ⟨z,v⟩ := exists_sizes l
  obtain ⟨a,b,c,d⟩ := ceiling v h u t (by omega)
  exact ⟨_,large v h u t e,d,c.le,z,v,a,b⟩

theorem only_one (v : Sizes l z) (h : Legal l) (m : Marked K l) (n : l.sum < K*K) :
    z.filter (fun x => decide (K ≤ x)) = [peak z] := by
  obtain ⟨_,y,u,a,_⟩ := m
  rw [sizes_unique u v] at a
  exact solitary a (lt_of_le_of_lt (pair_bound v h) n)

theorem minimum (h : Legal l) (m : Marked K l) : K ≤ l.sum := by
  obtain ⟨_,z,v,a,_⟩ := m
  have b := peak_sum z
  rw [height v] at b
  exact a.trans (b.trans (Script.gap_limit h))

/-- A marker at the front is a source term. In every other case,
discard the first run to get another marked list of smaller length. -/
theorem remove (h : Legal l) (m : Marked K l) :
    ∃ p k r, l = List.replicate k p ++ r ∧ 0 < k ∧ Rank.Single p r ∧
      Legal (p::r) ∧ r.sum < l.sum ∧
        (K ≤ k ∧ k < 2*K ∨ k < K ∧ Marked K r) := by
  obtain ⟨d,z,v,a,b⟩ := m
  cases v with
  | nil => rw [peak] at a b;omega
  | @more p k r u e s c =>
    have g := copies e h
    have j := Nat.mul_pos e g.2.1
    have y : r.sum < (List.replicate k p ++ r).sum := by
      rw [List.sum_append,List.sum_replicate,smul_eq_mul]
      omega
    refine ⟨p,k,r,rfl,e,s,g,y,?_⟩
    rw [peak] at a b
    rw [List.length_append,List.length_replicate] at d
    by_cases f : K ≤ k
    · exact Or.inl ⟨f,by omega⟩
    exact Or.inr ⟨by omega,by omega,u,c,by omega,by omega⟩

theorem source (e : K ≤ k) (s : Rank.Single p l)
    (h : Legal (p::l)) (a : (List.replicate k p ++ l).sum ≤ n) :
    K*p ≤ n ∧ K*l.sum ≤ 2*n := by
  rw [List.sum_append,List.sum_replicate,smul_eq_mul] at a
  have b := Nat.mul_le_mul_right p e
  have c := Nat.mul_le_mul_left K (Rank.single_ratio h s)
  rw [show K*(2*p) = 2*(K*p) by ring] at c
  omega

end Tall
end Gaps
