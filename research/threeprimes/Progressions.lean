import Reach

noncomputable section
open Filter Topology Set
namespace ThreePrimes.Sol

variable {R L : ℕ} {C : ℝ} {x y z : Space}

theorem step_point (hr : 0 < R) (C : ℝ) :
    ∃ (L : ℕ) (z : Space), 0 < L ∧ C < L ∧ R.Coprime L ∧
      Valid R z ∧ L • z = 0 ∧ z 0 = red (1/L) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (max C 1+1)
  let L := R*b-1
  have hs := Nat.le_mul_of_pos_left b hr
  have hb' : 2 < b := by exact_mod_cast (show (2:ℝ) < b by linarith [le_max_right C 1])
  have he : R*b = L+1 := by unfold L; omega
  have hl : 0 < L := by omega
  let w := red (1/(L:ℝ))
  have hw : L • w = 0 := by
    unfold w
    rw [← red_mul,red_zero]
    exact ⟨1,by push_cast; field_simp⟩
  refine ⟨L,fun i => b^i • w,hl,?_,?_,?_,?_,by simp [w]⟩
  · have hb'' : (b:ℝ) ≤ (L:ℝ)+1 := by exact_mod_cast (show b ≤ L+1 by omega)
    linarith [le_max_left C 1]
  · apply Nat.coprime_of_dvd
    intro p hp hd hd'
    have ha : p ∣ L+1 := he ▸ (dvd_mul_of_dvd_left hd b)
    exact hp.not_dvd_one ((Nat.dvd_add_right hd').mp ha)
  · intro j
    change R • b^(j+1) • w = b^j • w
    rw [pow_succ',← mul_smul,← mul_assoc,he,add_mul,one_mul,add_smul,mul_comm L,mul_smul,hw,
      smul_zero,zero_add]
  ext1 j
  simp [smul_comm L (b^j),hw]

theorem grid_hit (hl : 0 < L) (hc : C < L) (x : Circle1) :
    ∃ j : ℕ, j < L ∧ Hit C 1 (x+j • red (1/L)) := by
  obtain ⟨a,rfl⟩ := red_onto x
  let w := a-⌊a⌋-1
  have hw : -1 ≤ w := by unfold w; linarith [Int.floor_le a]
  have hw' : w < 0 := by unfold w; linarith [Int.lt_floor_add_one a]
  have he : red a = red w := (red_eq _ _).mpr ⟨⌊a⌋+1,by unfold w; push_cast; ring⟩
  let j := ⌈-(L:ℝ)*w⌉-1
  have hj : (j:ℝ) < -L*w := by unfold j; push_cast; linarith [Int.ceil_lt_add_one (-(L:ℝ)*w)]
  have hj' : -L*w ≤ (j:ℝ)+1 := by unfold j; push_cast; linarith [Int.le_ceil (-(L:ℝ)*w)]
  have hj0 : -1 < j := by
    exact_mod_cast (show (-1:ℝ) < j by nlinarith [show (0:ℝ) < L by positivity])
  have ht : (j:ℝ) < L := by nlinarith [show (0:ℝ) < L by positivity]
  have hm : (j.toNat:ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ j by omega)
  let e := -(w+j.toNat*(1/(L:ℝ)))
  have hp : 0 < (L:ℝ) := by positivity
  have hle : (L:ℝ)*e = -L*w-j := by unfold e; rw [hm]; field_simp; ring
  have hpos : 0 < e := pos_of_mul_pos_right (by linarith : 0 < (L:ℝ)*e) hp.le
  have hc' := mul_lt_mul_of_pos_right hc hpos
  refine ⟨j.toNat,by exact_mod_cast (show (j.toNat:ℝ) < L by linarith),e,hpos,by linarith,
    by linarith,?_⟩
  rw [he,← red_mul,← map_add]
  simp [e]

theorem reach_torsion (hr : 0 < R) (hd : DenseScales R) (am : Amplify R)
    (hx : Safe R C x) : ∃ (L : ℕ) (y : Space), Reach R L x y ∧ Tor y := by
  obtain ⟨L,z,hl,hc,hcop,hz,he,h0⟩ := step_point hr C
  by_contra! h
  have step (n : ℕ) : ∃ y, ∀ j : ℕ, j ≤ n → Reach R L x (y+j • z) := by
    induction n with
    | zero =>
      refine ⟨x,fun j hj => ?_⟩
      simpa [show j = 0 by omega] using Reach.refl R L x
    | succ n ih =>
      obtain ⟨y,hy⟩ := ih
      have ha : Reach R L x y := by simpa using hy 0 (Nat.zero_le _)
      have hb := ha.safe hx
      obtain ⟨b,hb1,hb2⟩ := split_limits hr hd am hl hcop hb.1
        (fun hn => h L y ha (hb.tor hr hd hn)) hz
      have hv (j : ℕ) : Valid R (j • z) := by
        intro i
        simp only [Pi.smul_apply,smul_comm R j,hz i]
      have hh (j : ℕ) : L • j • z = 0 := by rw [smul_comm,he,smul_zero]
      refine ⟨b,fun j hj => ?_⟩
      cases j with
      | zero => simpa using ha.trans hb1
      | succ i =>
        rw [succ_nsmul',← add_assoc]
        exact (hy i (by omega)).trans (hb2.add (hv i) (hh i))
  obtain ⟨w,hw⟩ := step L
  obtain ⟨j,hj,hj'⟩ := grid_hit hl hc (w 0)
  exact ((hw j hj.le).safe hx).base (by simpa [h0] using hj')

end ThreePrimes.Sol
