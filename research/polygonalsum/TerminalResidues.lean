import TerminalGrid

/-!
# Passing from the masks back to the integers

If both normalized offsets pass, the distance between their final
remainders must be one of four odd multiples of the final power of three.
The computed masks exclude all four possibilities.
-/
namespace PentagonalTail
namespace Terminal

def Bucket (k : ℕ) : Prop := 8 ≤ k ∧ k < 24

def Admissible (k Z : ℕ) : Prop :=
  Z % size k 0 ≤ upper k/665 ∧ ∀ i, 1 ≤ i → i ≤ 126 → ∀ j ≤ depth k i,
    Z % (size k i/2^j) ≤ size k i/2^j - length k i j

theorem param {k i : ℕ} (hk : Bucket k) (hi : i < 126) :
    let p := size k (i+1)
    let g := p/3
    let a := power k (i+1)
    2 ≤ a ∧ p ≤ 8 * lower k ∧ den a * upper k ^ 2 ≤ num a * p ^ 2 ∧
    g ∣ size k i ∧ g ∣ p ∧ size k i ≤ 4*g ∧ p ≤ 4*g := by
  obtain ⟨hl,hu⟩ := hk
  have ht := parameter_check ⟨k-8,by omega⟩ ⟨i,hi⟩
  simp only [Nat.sub_add_cancel hl] at ht
  exact ht

theorem endpoints {k : ℕ} (hk : Bucket k) :
    size k 0 ≤ lower k ∧ upper k < 665 * size k 0 ∧
    size k 126 ≤ 8 * 3^126 ∧ 2 ∣ size k 126 ∧ 3^126 ∣ size k 126 := by
  obtain ⟨hl,hu⟩ := hk
  have ht := end_check ⟨k-8,by omega⟩
  simp only [Nat.sub_add_cancel hl] at ht
  exact ⟨ht.1,ht.2.1,ht.2.2.2⟩

theorem size_pos (k i : ℕ) : 0 < size k i := by
  unfold size
  split
  · split <;> decide
  · positivity

theorem size_eq {k i : ℕ} (h : 1 ≤ i) :
    size k i = 2^(power k i)*3^i := if_neg (by omega)

theorem half_size {k i j : ℕ} (hi : 1 ≤ i) (hj : j ≤ depth k i) :
    size k i / 2^j = 2^(power k i-j)*3^i ∧
    2^j * (size k i / 2^j) = size k i := by
  have h : j ≤ power k i :=
    (le_min_iff.mp hj).2.trans (Nat.sub_le _ _)
  have he : 2^j * (2^(power k i-j)*3^i) = size k i := by
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le h, size_eq hi]
  constructor
  · rw [← he, Nat.mul_div_cancel_left _ (by positivity)]
  · have hd : 2^j ∣ size k i := dvd_of_mul_right_eq _ he
    exact Nat.mul_div_cancel' hd

theorem combined {k Z i : ℕ} (h : Admissible k Z) (hi : 1 ≤ i) (hu : i ≤ 126) :
    tracked grid (combine k i (depth k i)) (Z % size k i) := by
  have part (j : ℕ) (hj : j ≤ depth k i) :
      tracked grid (cuts k i j) (Z % size k i) := by
    have he := (half_size hi hj).2
    apply stripes_track
    · rw [he]
      exact Nat.mod_lt _ (size_pos _ _)
    · rw [Nat.mod_mod_of_dvd _ (dvd_of_mul_left_eq _ he)]
      exact h.2 i hi hu j hj
  suffices ∀ j ≤ depth k i, tracked grid (combine k i j) (Z % size k i) from
    this _ le_rfl
  intro j hj
  induction j with
  | zero => exact part 0 hj
  | succ j ih =>
    rw [combine]
    exact tracked_and (ih (by omega)) (part _ hj)

theorem propagate {k Z : ℕ} (hk : Bucket k) (h : Admissible k Z)
    (i : ℕ) (hi : i ≤ 126) : tracked grid (states k i) (Z%size k i) := by
  induction i with
  | zero => exact strip_tracks _ _ _ _ (Nat.zero_le _) h.1
  | succ i ih =>
    obtain ⟨_,_,_,hg,hg',hh,hh'⟩ := param hk (by omega : i < 126)
    rw [states]
    apply tracked_and _ (combined h (by omega) hi)
    apply move_three _ _ _ _ _ grid_pos (ih (by omega))
    · exact (Nat.mod_lt _ (size_pos _ _)).trans_le hh
    · exact (Nat.mod_lt _ (size_pos _ _)).trans_le hh'
    · exact ((Nat.mod_modEq _ _).of_dvd hg).trans ((Nat.mod_modEq _ _).of_dvd hg').symm

theorem no_pair {k x y : ℕ} (hk : Bucket k) (hx : tracked grid (states k 126) x)
    (hy : tracked grid (states k 126) y) (hxy : x ≤ y) (hu : y < 8*3^126)
    (he : x ≡ y [MOD 3^126]) (hne : x%2 ≠ y%2) : False := by
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' hxy).mp he
  rw [Nat.mul_comm] at hi
  have hd : x+i*3^126 = y := by omega
  have hlt : i < 8 := Nat.lt_of_mul_lt_mul_right (show i*3^126 < 8*3^126 by omega)
  have hodd : i%2 = 1 := by
    have h₁ := congrArg (fun t : ℕ => t%2) hd
    change (x+i*3^126)%2 = y%2 at h₁
    rw [Nat.add_mod, Nat.mul_mod, show (3:ℕ)^126%2=1 by decide] at h₁
    omega
  have hm := translate_tracks _ _ _ x y grid_pos hx (Or.inl hd)
  have hf : tracked grid (excluded k) y := by
    apply tracked_and hy
    unfold tracked at hm ⊢
    simp only [Nat.testBit_or,Bool.or_eq_true]
    rcases (show i=1 ∨ i=3 ∨ i=5 ∨ i=7 by omega) with rfl|rfl|rfl|rfl
    · rw [Nat.one_mul] at hm
      exact Or.inl (Or.inl (Or.inl hm))
    · exact Or.inl (Or.inl (Or.inr hm))
    · exact Or.inl (Or.inr hm)
    · exact Or.inr hm
  obtain ⟨hl,hu'⟩ := hk
  have hc := excluded_check ⟨k-8,by omega⟩
  simp only [Nat.sub_add_cancel hl] at hc
  simp [tracked,hc] at hf

theorem incompatible {k X Y : ℕ} (hk : Bucket k)
    (hx : Admissible k X) (hy : Admissible k Y)
    (he : X ≡ Y [MOD 3^126]) (hne : X%2 ≠ Y%2) : False := by
  obtain ⟨_,_,hu,h₂,h₃⟩ := endpoints hk
  have ht := (((Nat.mod_modEq X _).of_dvd h₃).trans he).trans
    ((Nat.mod_modEq Y _).of_dvd h₃).symm
  have hv : X%size k 126%2 ≠ Y%size k 126%2 := by
    rwa [Nat.mod_mod_of_dvd _ h₂, Nat.mod_mod_of_dvd _ h₂]
  have hx' := propagate hk hx 126 le_rfl
  have hy' := propagate hk hy 126 le_rfl
  rcases le_total (X%size k 126) (Y%size k 126) with h | h
  · exact no_pair hk hx' hy' h ((Nat.mod_lt _ (size_pos _ _)).trans_le hu) ht hv
  · exact no_pair hk hy' hx' h ((Nat.mod_lt _ (size_pos _ _)).trans_le hu) ht.symm (Ne.symm hv)

end Terminal
end PentagonalTail
