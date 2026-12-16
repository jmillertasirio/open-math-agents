import DivisorCover

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Cert

/-- Coverage after e layers with the same multiplier r. -/
def width (a r : ℕ) : ℕ → ℕ
  | 0 => a
  | i+1 => a+r*width a r i

lemma power {n a r : ℕ} (fn_ : Filled n a) (pos : 0 < n)
    (hr : 0 < r) (small : r ≤ a+1) (no : ¬ r ∣ n) (e : ℕ) :
    Filled (n*r^e) (width a r e) := by
  induction e with
  | zero => simpa [width]
  | succ e ih =>
    rw [pow_succ',mul_left_comm n r,width]
    exact layer fn_ ih (by positivity) (dvd_mul_right _ _) hr small no

abbrev Factors := List (ℕ × ℕ)

def go (target : ℕ) : ℕ → ℕ → Factors → Bool
  | m, a, [] => decide (target = m ∧ m ≤ a)
  | m, a, (r,e)::xs =>
    decide (0 < r ∧ r ≤ a+1 ∧ m%r ≠ 0) && go target (m*r^e) (width a r e) xs

lemma go_practical {target m a : ℕ} {xs : Factors} (pos : 0 < m)
    (cs : Filled m a) (h : go target m a xs = true) : IsPractical target := by
  induction xs generalizing m a with
  | nil =>
    simp only [go,decide_eq_true_eq] at h
    obtain ⟨rfl,le⟩ := h
    exact ⟨pos,fun _ hk => cs _ (hk.trans le)⟩
  | cons re xs ih =>
    obtain ⟨r,e⟩ := re
    simp only [go,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hr,cap,no⟩,next⟩ := h
    exact ih (by positivity : 0 < m*r^e)
      (power cs pos hr cap (fun dv => no (Nat.mod_eq_zero_of_dvd dv)) e) next

def valid (n : ℕ) (xs : Factors) := go n 1 1 xs

theorem practical {n : ℕ} {xs : Factors} (v : valid n xs) : IsPractical n :=
  go_practical (by decide : 0 < 1) start v

end Cert

end PracticalTree
