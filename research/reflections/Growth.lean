import Counts
import Sphere

/-!
# The growth bound

At every five steps in k, concatenation costs 159 choices while
the lower bound has an exponential factor 3^5 = 243.
-/

namespace TriCount

theorem sparse (k : ℕ) (lo : 15≤k) :
    ∃ a, Bound (2*k+1) a ∧ 400*(k+1)*a < 3^k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : k<20
    · interval_cases k
      · exact ⟨_,count31,by decide⟩
      · exact ⟨_,count33,by decide⟩
      · exact ⟨_,count35,by decide⟩
      · exact ⟨_,count37,by decide⟩
      exact ⟨_,count39,by decide⟩
    obtain ⟨a,c,r⟩ := ih (k-5) (by omega) (by omega)
    let i := k-5
    have e : k=i+5 := by unfold i; omega
    refine ⟨a*159,?_,?_⟩
    · rw [show 2*k+1=2*(k-5)+1+10 by omega]
      exact compose c count10
    have u : 400*(k+1)*159≤400*(i+1)*243 := by omega
    calc
      400*(k+1)*(a*159) = 400*(k+1)*159*a := by ring
      _ ≤ 400*(i+1)*243*a := Nat.mul_le_mul_right _ u
      _ = 400*(i+1)*a*243 := by ring
      _ < 3^i*243 := Nat.mul_lt_mul_of_pos_right r (by decide)
      _ = 3^k := by rw [e,pow_add]; rfl

theorem band_index {N j : ℕ} (lo : 3*9^j ≤ N) :
    ∃ k, j≤k ∧ 3*9^k≤N ∧ N<3*9^(k+1) := by
  have p : 0 < 9^j := by positivity
  have k := Nat.le_log_of_pow_le (b:=9) (by decide) (show 9^j≤N/3 by omega)
  have a := Nat.pow_log_le_self 9 (show N/3≠0 by omega)
  have b := Nat.lt_pow_succ_log_self (b:=9) (by decide) (N/3)
  exact ⟨_,k,by omega,by omega⟩

theorem upper_low {n : ℕ} (g : Gap n) (lo : radius n < 3*9^15)
    (S : Finset Triple) (s : ∀ u ∈ S, On (radius n) u) :
    S.card ≤ 22884 :=
  few (k:=14) g lo count29 S s

theorem upper_high {n k : ℕ} (g : Gap n) (h : 15≤k) (hi : radius n<3*9^(k+1))
    (S : Finset Triple) (s : ∀ u ∈ S, On (radius n) u) :
    400*(k+1)*S.card < 12*3^k := by
  obtain ⟨a,c,r⟩ := sparse k h
  calc
    400*(k+1)*S.card ≤ 400*(k+1)*(12*a) := Nat.mul_le_mul_left _ (few g hi c S s)
    _ = 12*(400*(k+1)*a) := by ring
    _ < 12*3^k := Nat.mul_lt_mul_of_pos_left r (by decide)

end TriCount
