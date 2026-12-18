import Torsion

noncomputable section
open Filter Topology Set
namespace ThreePrimes.Sol

variable {N p n c Q : ℕ} {x : Circle1}

theorem residue (z : Circle1) : ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ red a = z := by
  obtain ⟨t,rfl⟩ := red_onto z
  refine ⟨t-⌊t⌋,by linarith [Int.floor_le t],by linarith [Int.lt_floor_add_one t],?_⟩
  exact (red_eq _ _).mpr ⟨-⌊t⌋,by push_cast; ring⟩

theorem finite_grid (hN : 0 < N) (h : N • x = 0) :
    ∃ j : ℕ, j < N ∧ red (j/(N:ℝ)) = x := by
  obtain ⟨a,ha,hb,rfl⟩ := residue x
  rw [← red_mul,red_zero] at h
  obtain ⟨z,hz⟩ := h
  have h0 : 0 ≤ z := by exact_mod_cast (show 0 ≤ (z:ℝ) by rw [← hz]; positivity)
  have he : (z.toNat:ℝ) = N*a := by rw [hz]; exact_mod_cast Int.toNat_of_nonneg h0
  refine ⟨z.toNat,?_,?_⟩
  · exact_mod_cast (show (z.toNat:ℝ) < N by rw [he]; nlinarith [show (0:ℝ) < N by positivity])
  rw [he,mul_div_cancel_left₀ _ (by positivity)]

theorem grid_near (hN : 0 < N) (z : Circle1) :
    ∃ (w : Circle1) (t : ℝ), N • w = 0 ∧ |t| < 1/(N:ℝ) ∧ z = w+red t := by
  obtain ⟨a,_,_,rfl⟩ := residue z
  let j := ⌊(N:ℝ)*a⌋
  let b := (j:ℝ)/N
  refine ⟨red b,a-b,?_,?_,by rw [map_sub,add_sub_cancel]⟩
  · rw [← red_mul,red_zero]
    exact ⟨j,mul_div_cancel₀ _ (by positivity)⟩
  have hb : b ≤ a := (div_le_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact Int.floor_le _)
  rw [abs_of_nonneg (sub_nonneg.mpr hb)]
  unfold b j
  have he := Int.lt_floor_add_one (a*(N:ℝ))
  field_simp
  linarith

theorem full_grid (hp : 0 < p) (hx : addOrderOf x = p^(n+c))
    (ho : orderOf (Q : ZMod (p^(n+c))) = p^n) (hc : Q ≡ 1 [MOD p^c])
    {y : Circle1} (hy : p^n • y = 0) : ∃ i < p^n, Q^i • x - x = y := by
  classical
  let f := fun i : ℕ => Q^i • x - x
  let T := (Finset.range (p^n)).image (fun j : ℕ => red (j/(↑(p^n : ℕ):ℝ)))
  have hN : 0 < p^n := by positivity
  have hs {w : Circle1} (h : p^n • w = 0) : w ∈ T := by
    obtain ⟨j,hj,he⟩ := finite_grid hN h
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,he⟩
  have hm : MapsTo f (Finset.range (p^n) : Set ℕ) (T : Set Circle1) := by
    intro i _
    apply hs
    unfold f
    rw [smul_sub,sub_eq_zero,← mul_smul,nsmul_eq_nsmul_iff_modEq,hx,pow_add]
    simpa using ((hc.pow i).mul_left' (p^n))
  have hi : InjOn f (Finset.range (p^n) : Set ℕ) := by
    intro i h1 j h2 he
    change Q^i • x - x = Q^j • x - x at he
    have hh : Q^i • x = Q^j • x := by simpa using congrArg (· + x) he
    have he' := nsmul_eq_nsmul_iff_modEq.mp hh
    rw [hx,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow] at he'
    apply pow_injOn_Iio_orderOf (x := (Q : ZMod (p^(n+c)))) _ _ he'
    · rw [mem_Iio,ho]; exact Finset.mem_range.mp h1
    rw [mem_Iio,ho]; exact Finset.mem_range.mp h2
  obtain ⟨i,hi',he⟩ := Finset.surjOn_of_injOn_of_card_le f hm hi Finset.card_image_le (hs hy)
  exact ⟨i,Finset.mem_range.mp hi',he⟩

end ThreePrimes.Sol
