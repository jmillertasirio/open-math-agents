import TerminalCap
import Separate

/-!
# A lower bound for one of the two remainders

Use the last 126 ternary transitions after the range of stable remainders.
If both values were below K / 665, the normalized offsets would form an
incompatible pair in the terminal calculation.
-/
namespace PentagonalTail
namespace Terminal
open OMA.S_oeis_a373421

theorem select_bucket {K w : ℕ} (hw : 0 < w) (hl : 2^200*w ≤ K)
    (hu : K < ratioBound*w) :
    ∃ k, Bucket k ∧ lower k*w ≤ K ∧ K < upper k*w := by
  let k := K/(quantum*w)
  have hq : 0 < quantum*w := by unfold quantum; positivity
  have h₀ : 8 ≤ k := (Nat.le_div_iff_mul_le hq).mpr (by
    rw [← Nat.mul_assoc,show 8*quantum = 2^200 by decide]
    exact hl)
  have h₁ : k < 24 := (Nat.div_lt_iff_lt_mul hq).mpr (by
    rw [← Nat.mul_assoc,show 24*quantum = ratioBound by decide]
    exact hu)
  refine ⟨k,⟨h₀,h₁⟩,?_,?_⟩
  · rw [lower,Nat.mul_assoc]
    exact Nat.div_mul_le_self _ _
  · rw [upper,Nat.mul_assoc]
    exact (Nat.div_lt_iff_lt_mul hq).mp (by change k < k+1; omega)

theorem initial {k K X B d : ℕ} (hk : Bucket k) (hl : lower k*3^B ≤ K)
    (hu : K < upper k*3^B) (hs : SmallRemainder X K B d) (hd : 665*d < K) :
    X/3^B % size k 0 ≤ upper k/665 := by
  obtain ⟨_,a,ha,he⟩ := hs
  obtain ⟨h₀,h₁,_⟩ := endpoints hk
  have hp : 0 < 3^B := by positivity
  have hle : size k 0 ≤ 2^a := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_right _ h₀).trans (hl.trans ha)) hp
  have hv : size k 0 ∣ 2^a := by
    obtain ⟨m,hm⟩ : ∃ m : ℕ, size k 0 = 2^m := by
      unfold size
      rw [if_pos rfl]
      split
      · exact ⟨200,rfl⟩
      · exact ⟨201,rfl⟩
    rw [hm] at hle ⊢
    exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hle)
  have hz : 3^B * size k 0 ∣ 2^a*3^B := by
    rw [Nat.mul_comm]
    exact Nat.mul_dvd_mul_right hv _
  have hlt : d < 3^B * size k 0 := by
    have ht := hd.trans (hu.trans (Nat.mul_lt_mul_of_pos_right h₁ hp))
    rw [Nat.mul_assoc, Nat.mul_comm _ (3^B)] at ht
    exact Nat.lt_of_mul_lt_mul_left ht
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd X hz, he, Nat.mod_eq_of_lt hlt]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 665)).mpr
  apply Nat.le_of_mul_le_mul_right _ hp
  have hv' := Nat.mul_le_mul_left 665 (Nat.div_mul_le_self d (3^B))
  rw [Nat.mul_comm _ 665,Nat.mul_assoc]
  exact hv'.trans (hd.trans hu).le

theorem size_test {k K w i j : ℕ} (hk : Bucket k) (hu : K < upper k*w)
    (hi : 1 ≤ i) (hi' : i ≤ 126) (hj : j ≤ depth k i) :
    let a := power k i-j
    let t := size k i / 2^j
    length k i j ≤ lower k ∧ (den a*K^2 ≤ num a*(w*t)^2 ∨
      2*den a*K*(length k i j*w) ≤ num a*(w*t)^2) := by
  dsimp only
  by_cases hj₀ : j = 0
  · subst j
    simp only [length,if_true,le_refl,true_and,Nat.sub_zero,pow_zero,Nat.div_one]
    left
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have ht := (param hk (by omega : r < 126)).2.2.1
    calc
      _ ≤ den (power k (r+1))*(upper k*w)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu.le 2)
      _ = den (power k (r+1))*upper k^2*w^2 := by ring
      _ ≤ num (power k (r+1))*size k (r+1)^2*w^2 := Nat.mul_le_mul_right _ ht
      _ = _ := by ring
  · let a := power k i-j
    let t := size k i / 2^j
    have hlen : length k i j = min (lower k) (num a * t^2 / (2*den a*upper k)) := by
      simp only [length,if_neg hj₀,a,t]
    refine ⟨by rw [hlen]; exact min_le_left _ _, Or.inr ?_⟩
    have hd : length k i j * (2*den a*upper k) ≤ num a * t^2 := by
      rw [hlen]
      exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
    calc
      _ ≤ 2*den a*(upper k*w)*(length k i j*w) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu.le)
      _ = length k i j * (2*den a*upper k)*w^2 := by ring
      _ ≤ num a * t^2*w^2 := Nat.mul_le_mul_right _ hd
      _ = num a * (w*t)^2 := by ring

theorem admissible_of_small {n K X B k d : ℕ} (hb : Boundary n K) (hx : Supply n K X)
    (bad : ¬IsRepresentable n) (hB : 67 ≤ B) (hk : Bucket k)
    (hl : lower k*3^B ≤ K) (hu : K < upper k*3^B)
    (hs : SmallRemainder X K B d) (hd : 665*d < K) : Admissible k (X/3^B) := by
  refine ⟨initial hk hl hu hs hd, ?_⟩
  intro i hi hi' j hj
  obtain ⟨hq,hsize⟩ := size_test hk hu hi hi' hj
  have hp : 3^B * (size k i / 2^j) = 2^(power k i-j)*3^(B+i) := by
    rw [(half_size hi hj).1,pow_add]
    ring
  have ht : 2 ≤ power k i ∧ size k i ≤ 8*lower k := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have h := param hk (by omega : r < 126)
    exact ⟨h.1,h.2.1⟩
  have ha : 2 ≤ power k i-j := by
    have h := (le_min_iff.mp hj).2
    omega
  have hs' : 3^B*(size k i / 2^j) ≤ 8*K := by
    have hg := (Nat.div_le_self (size k i) (2^j)).trans ht.2
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ hg).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hl)
  have hle := (Nat.mul_le_mul_right (3^B) hq).trans hl
  exact to_blocks (by positivity) (forbidden hb hx bad ha (by omega) hp hs' hle hsize)

end Terminal
end PentagonalTail
