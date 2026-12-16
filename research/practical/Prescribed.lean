import Neighbors

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Gaps

/-- For each k ≥ 2 and H, all sufficiently large dyadic intervals contain
even examples of *both* branches with q(n)-n exactly 3^k+1. At the actual
next value of either example, the next split has q(a(n))-a(n) > H. -/
theorem prescribed {k H N : ℕ} (hk : 2 ≤ k) (hn : threshold (3^k) H ≤ N) :
    (∃ n : ℕ, N < n ∧ n ≤ 2*N ∧ 2 ∣ n ∧ q n = n+1+3^k ∧
      a n = q n ∧ a n % 12 = 6 ∧ a n+H < q (a n)) ∧
    (∃ n : ℕ, N < n ∧ n ≤ 2*N ∧ 2 ∣ n ∧ q n = n+1+3^k ∧
      4 ∣ q n ∧ a n = q n / 2 ∧ a n+H < q (a n)) := by
  let h := 3^k
  have hh : 9 ≤ h := Nat.pow_le_pow_right (by decide : 0 < 3) hk
  have h3 : 3 ∣ h := dvd_pow_self _ (by omega)
  have od : h%2 = 1 := Nat.odd_iff.mp (show Odd h from (show Odd (3 : ℕ) by decide).pow)
  have np : 18 ≤ N := (threshold_size hh).trans hn
  obtain ⟨⟨X,l,u,m,iso,px,px'⟩, ⟨Y,l',u',m',iso',half,d3,py,py'⟩⟩ :=
    neighbors rfl hh hn
  constructor
  · let n := X+h-1
    have e : n+1 = X+h := by unfold n; omega
    have qx : q n = X+2*h := exact_split iso (by omega) e (by omega) (by omega) px px'
    have nd : ¬4 ∣ q n := by omega
    have eq : a n = q n := by rw [a,if_neg nd]
    refine ⟨n,by omega,by omega,by omega,by change q n = n+1+h; omega,eq,?_,?_⟩
    · rw [eq]
      exact mod_practical (qx.symm ▸ px') (by omega) nd
    rw [eq,qx]
    have d3x := (dvd_mul_of_dvd_right h3 2).trans (iso _ (by omega) (by omega) px')
    exact isolated_gap (by omega) h3 iso d3x (by omega) (by omega)
  let n := Y-h-1
  have e : n+1 = Y-2*h+h := by unfold n; omega
  have qy : q n = Y := by
    have t : Y-2*h + 2*h = Y := by omega
    exact (exact_split iso' (by omega) e (by omega) (by omega) py' (by rwa [t])).trans t
  have d : 4 ∣ q n := by omega
  have eq : a n = q n/2 := by rw [a,if_pos d]
  refine ⟨n,by omega,by omega,by omega,by change q n = n+1+h; omega,d,eq,?_⟩
  rw [eq,qy]
  exact isolated_gap (by omega) h3 half d3 (by omega) (by omega)

end Gaps

end PracticalOrbit
