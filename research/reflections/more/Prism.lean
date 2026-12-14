import Fit

/-!
# Number of points in a segment

The word fixes the point using only the cone at the midpoint.
The bound applies to any finite set of normalized points.
-/

namespace Multiplicity

open TriCount

variable {n l k a b m : ℕ} {t u : V}

theorem identifies (w : radius n<3*9^(k+1)) (a : Point (radius n) t)
    (b : Point (radius n) u) (r : Fits (2*k+1) t) (s : Fits (2*k+1) u)
    (f : marks (2*k+1) t=marks (2*k+1) u) : t=u := by
  have g := marked a (mod4 n)
  have j := (marked b (mod4 n)).2
  have h := decode a b f
  rw [marks,marks,List.cons.injEq] at f
  rw [←f.1] at j
  have z := final_mark k g.1 g.2
  have v := final_mark k g.1 j
  rw [←shorten (by omega : k≤2*k) h] at v
  have p := final_lt (word k t) g.1
  have c := r k (by omega)
  have d := s k (by omega)
  rw [←mark_unique p z] at c
  rw [←mark_unique p v] at d
  apply walk_inj k a b
  refine unique (walk_pt k a) (walk_pt k b) z v c d (by positivity)
    ?_ ?_ (middle a b h)
  · exact Int.odd_iff.mp ((by decide : Odd (3:ℤ)).pow)
  rw [←pow_mul,mul_comm (k+1),pow_mul,show (3:ℤ)^2=9 by decide]
  exact_mod_cast w

theorem fitting (w : radius n<3*9^(k+1)) (c : Size (2*k+1) a)
    (S : Finset V) (h : ∀ v∈S, Point (radius n) v) (p : ∀ v∈S, Fits (2*k+1) v) :
    S.card≤a := by
  obtain ⟨L,u,r⟩ := c
  refine le_trans (b:=L.toFinset.card) ?_ ((List.toFinset_card_le L).trans u)
  apply Finset.card_le_card_of_injOn (marks (2*k+1))
  · intro v e
    exact List.mem_toFinset.mpr (r n v (p v e) (h v e))
  intro t i v j
  exact identifies w (h t i) (h v j) (p t i) (p v j)

theorem size10 : Size 10 159 := by
  apply chunk (by decide)
  rw [packed_count]
  decide +kernel

theorem size21 : Size 21 911 := by
  apply chunk (by decide)
  rw [packed_count]
  decide +kernel

theorem size23 : Size 23 1109 := by
  apply chunk (by decide)
  rw [packed_count]
  decide +kernel

theorem size25 : Size 25 1339 := by
  apply chunk (by decide)
  rw [packed_count]
  decide +kernel

theorem size27 : Size 27 1603 := by
  apply chunk (by decide)
  rw [packed_count]
  decide +kernel

theorem size29 : Size 29 1907 := by
  apply chunk (by decide)
  rw [packed_count]
  decide +kernel

theorem size31 : Size 31 2239 := by
  apply chunk (by decide)
  rw [packed_count]
  decide +kernel

theorem size33 : Size 33 2583 := by
  apply chunk (by decide)
  rw [packed_count]
  decide +kernel

theorem size35 : Size 35 2953 := by
  apply chunk (by decide)
  rw [packed_count]
  decide +kernel

theorem size37 : Size 37 3337 := by
  apply chunk (by decide)
  rw [packed_count]
  decide +kernel

theorem size39 : Size 39 3743 := by
  apply chunk (by decide)
  rw [packed_count]
  decide +kernel

theorem slow (k : ℕ) (lo : 11≤k) :
    ∃ a, Size (2*k+1) a ∧ 6*(k+1)*(a+72*(k+1)) < 3^k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : k<16
    · interval_cases k
      · exact ⟨_,size23,by decide⟩
      · exact ⟨_,size25,by decide⟩
      · exact ⟨_,size27,by decide⟩
      · exact ⟨_,size29,by decide⟩
      exact ⟨_,size31,by decide⟩
    obtain ⟨a,c,r⟩ := ih (k-5) (by omega) (by omega)
    let i := k-5
    have e : k=i+5 := by unfold i; omega
    refine ⟨a*159,?_,?_⟩
    · rw [show 2*k+1=2*(k-5)+1+10 by omega]
      exact join_size c size10
    have u : 6*(k+1)*159≤6*(i+1)*243 := by omega
    calc
      6*(k+1)*(a*159+72*(k+1)) ≤ 6*(k+1)*(159*(a+72*(i+1))) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = 6*(k+1)*159*(a+72*(i+1)) := by ring
      _ ≤ 6*(i+1)*243*(a+72*(i+1)) := Nat.mul_le_mul_right _ u
      _ = 6*(i+1)*(a+72*(i+1))*243 := by ring
      _ < 3^i*243 := Nat.mul_lt_mul_of_pos_right r (by decide)
      _ = 3^k := by rw [e,pow_add]; rfl

end Multiplicity
