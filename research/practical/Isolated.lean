import GapRate

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Gaps

/-- C has the prime-to-three part of each small integer. Multiplying
it by h = 3^k then catches every small integer not divisible by h. -/
lemma capture {C h k L : ℕ} (eh : h = 3^k)
    (cover : ∀ i, 0 < i → i ≤ L → ¬3 ∣ i → i ∣ C)
    {j : ℕ} (pos : 0 < j) (le : j ≤ L) (nd : ¬h ∣ j) : j ∣ h*C := by
  obtain ⟨b,u,nu,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' 3 (by decide)
  have hu : 0 < u := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at eq; omega
  have l : u ≤ j := by rw [eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have lt : b < k := by
    by_contra! ge
    apply nd
    rw [eh,eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ ge) _
  rw [eq,eh]
  exact Nat.mul_dvd_mul (pow_dvd_pow _ lt.le) (cover _ hu (l.trans le) nu)

/-- In the indicated interval, all practical numbers lie in a single
arithmetic progression of step 2h. -/
def Isolated (T h r : ℕ) : Prop :=
  ∀ x, x ≤ T+r → T ≤ x+r → IsPractical x → 2*h ∣ x

lemma isolated_of_multiple {C T h k r : ℕ} (eh : h = 3^k) (ht : cutoff r+r+2 ≤ T)
    (cover : ∀ i, 0 < i → i ≤ cutoff r → ¬3 ∣ i → i ∣ C) (div : h*C ∣ T) :
    Isolated T h r := by
  intro x l u px
  have dx : h ∣ x := by
    by_contra nd
    have eq := rigid px (by omega : cutoff r ≤ x) l u
      (fun i hp le dv => (capture eh cover hp le (fun e => nd (e.trans dv))).trans div)
    exact nd (eq.symm ▸ (dvd_mul_right _ C).trans div)
  have co : Nat.Coprime 2 h := by rw [eh]; exact (Nat.Coprime.pow_right k (by decide))
  exact co.mul_dvd_of_dvd_of_dvd (even_practical px (by omega)) dx

/-- If p is either endpoint of a neighbouring pair, its next split
must extend outside the entire progression. -/
lemma isolated_gap {T h H p : ℕ} (hp : 4 ≤ p) (h3 : 3 ∣ h)
    (iso : Isolated T h (2*h+H)) (dp : 3 ∣ p)
    (l : p ≤ T+2*h) (u : T ≤ p+2*h) : p+H < q p := by
  obtain ⟨lt,_,px,py⟩ := q_ready hp
  by_contra! small
  have div : 3 ∣ 2*h := dvd_mul_of_dvd_right h3 _
  have dx := div.trans (iso _ (by omega) (by omega) px)
  have dy := div.trans (iso _ (by omega) (by omega) py)
  omega

/-- Two practical multiples of 2h at distance 2h are neighbours under
the isolation hypothesis. This fixes the exact minimum in Sun's map. -/
theorem exact_split {T h r x n : ℕ} (iso : Isolated T h r) (hh : 0 < h)
    (center : n+1 = x+h) (l : T ≤ x+r) (u : x+2*h ≤ T+r)
    (px : IsPractical x) (py : IsPractical (x+2*h)) : q n = x+2*h := by
  obtain ⟨lt,le,pq,_⟩ := q_comp (n := n) px py (by omega)
  rw [max_eq_right (Nat.le_add_right _ _)] at le
  have dx := iso x (by omega) l px
  have dq := iso (q n) (by omega) (by omega) pq
  have step := Nat.le_of_dvd (by omega : 0 < q n - x) (Nat.dvd_sub dq dx)
  omega

end Gaps

end PracticalOrbit
