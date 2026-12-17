import FactorTerminal
import Explicit

/-!
# One of the two stable remainders must be large

The grid uses units of c times the last stable power of three.
-/
namespace PentagonalTail
namespace Factor
open OMA.S_oeis_a373421 Terminal

theorem start {k K X B d c : ℕ} (hc : 0 < c) (hk : Bucket k) (hl : lower k*(c*3^B) ≤ K)
    (hu : K < upper k*(c*3^B)) (hs : Small X K c B d) (hd : 665*d < K) :
    X/(c*3^B) % size k 0 ≤ upper k/665 := by
  obtain ⟨_,a,ha,_,he⟩ := hs
  rw [Nat.mul_left_comm c (2^a)] at ha he
  obtain ⟨h₀,h₁,_⟩ := endpoints hk
  have hp : 0 < (c*3^B) := by positivity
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
  have hz : (c*3^B) * size k 0 ∣ 2^a*(c*3^B) := by
    rw [Nat.mul_comm]
    exact Nat.mul_dvd_mul_right hv _
  have hlt : d < (c*3^B) * size k 0 := by
    have ht := hd.trans (hu.trans (Nat.mul_lt_mul_of_pos_right h₁ hp))
    rw [Nat.mul_assoc, Nat.mul_comm _ ((c*3^B))] at ht
    exact Nat.lt_of_mul_lt_mul_left ht
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd X hz, he, Nat.mod_eq_of_lt hlt]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 665)).mpr
  apply Nat.le_of_mul_le_mul_right _ hp
  have hv' := Nat.mul_le_mul_left 665 (Nat.div_mul_le_self d ((c*3^B)))
  rw [Nat.mul_comm _ 665,Nat.mul_assoc]
  exact hv'.trans (hd.trans hu).le

theorem admissible {n K X B k d c : ℕ} (hb : Boundary n K) (hc : 0 < c)
    (hsz : Supported K c) (hx : Roots n K c X) (bad : ¬Realizes n c (K+X))
    (hB : 67 ≤ B) (hk : Bucket k)
    (hl : lower k*(c*3^B) ≤ K) (hu : K < upper k*(c*3^B))
    (hs : Small X K c B d) (hd : 665*d < K) : Admissible k (X/(c*3^B)) := by
  refine ⟨start hc hk hl hu hs hd, ?_⟩
  intro i hi hi' j hj
  obtain ⟨hq,hsize⟩ := size_test hk hu hi hi' hj
  have hp : (c*3^B) * (size k i / 2^j) = c*(2^(power k i-j)*3^(B+i)) := by
    rw [(half_size hi hj).1,pow_add]
    ring
  have ht : 2 ≤ power k i ∧ size k i ≤ 8*lower k := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have h := param hk (by omega : r < 126)
    exact ⟨h.1,h.2.1⟩
  have ha : 2 ≤ power k i-j := by
    have h := (le_min_iff.mp hj).2
    omega
  have hs' : (c*3^B)*(size k i / 2^j) ≤ 8*K := by
    have hg := (Nat.div_le_self (size k i) (2^j)).trans ht.2
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ hg).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hl)
  have hle := (Nat.mul_le_mul_right ((c*3^B)) hq).trans hl
  exact to_blocks (by positivity) (terminal_forbidden hb hc hsz (lower_period hk hu hi hi' hj)
    hx bad ha (by omega) hp hs' hle hsize)

theorem separate {n K X Y B c : ℕ} (hb : Boundary n K) (hc : 0 < c)
    (hsz : Supported K c) (hx : Roots n K c X) (hy : Roots n K c Y)
    (badX : ¬Realizes n c (K+X)) (badY : ¬Realizes n c (K+Y))
    (hB : 67 ≤ B) (hl : 2^200*(c*3^B) ≤ K) (hu : K < ratioBound*(c*3^B))
    (he : X ≡ Y [MOD c*3^B*3^126]) (hne : X%2 ≠ Y%2) :
    ∃ Z d, Roots n K c Z ∧ ¬Realizes n c (K+Z) ∧ K ≤ 665*d ∧
      ∀ b, 67 ≤ b → b ≤ B → Small Z K c b d := by
  have h : c*(2^194*3^(B-63)) ≤ K := by
    rw [Nat.mul_left_comm (2^200)] at hl
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by decide : 2^194 ≤ 2^200)
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le B 63)))).trans hl
  obtain ⟨d,hd⟩ := stable hb hc hsz hx badX hB h
  obtain ⟨e,hf⟩ := stable hb hc hsz hy badY hB h
  by_cases hd' : K ≤ 665*d
  · exact ⟨X,d,hx,badX,hd',hd⟩
  by_cases hv : K ≤ 665*e
  · exact ⟨Y,e,hy,badY,hv,hf⟩
  obtain ⟨hxy,hn⟩ := quotients he hne
  obtain ⟨k,hk,hl',hu'⟩ := select_bucket (by positivity) hl hu
  have hX := admissible hb hc hsz hx badX hB hk hl' hu' (hd B hB le_rfl) (by omega)
  have hY := admissible hb hc hsz hy badY hB hk hl' hu' (hf B hB le_rfl) (by omega)
  exact False.elim (incompatible hk hX hY hxy hn)

end Factor
end PentagonalTail
