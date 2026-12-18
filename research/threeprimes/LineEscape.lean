import Torsion

noncomputable section
open Filter Topology Set
namespace ThreePrimes.Sol

variable {R L : ℕ} {C : ℝ} {x : Space}

def DenseScales (R : ℕ) : Prop :=
  ∀ L : ℕ, 0 < L → R.Coprime L → ∀ a b : ℝ, 0 < a → a < b →
    ∃ u : Scale R, u.Fix L ∧ a < u.val ∧ u.val < b

def Amplify (R : ℕ) : Prop :=
  ∀ L : ℕ, 0 < L → R.Coprime L → ∀ z, Valid R z →
    ∀ d : ℕ → Space, (∀ i, Valid R (d i)) → (∀ i, ¬ OnLine R (d i)) →
      Tendsto d atTop (𝓝 0) → ∃ (f : ℕ → ℕ) (u : ℕ → Scale R),
        Tendsto f atTop atTop ∧ (∀ i, (u i).Fix L) ∧
        Tendsto (fun i => (u i).val) atTop (𝓝 1) ∧
        Tendsto (fun i => (u i).act (d (f i))) atTop (𝓝 z)

theorem DenseScales.near (hd : DenseScales R) (hl : 0 < L) (hc : R.Coprime L)
    {a : ℝ} (ha : 0 < a) :
    ∃ u : ℕ → Scale R, (∀ i, (u i).Fix L) ∧ (∀ i, a < (u i).val) ∧
      Tendsto (fun i => (u i).val) atTop (𝓝 a) := by
  choose u h1 h2 h3 using fun i : ℕ =>
    hd L hl hc a (a+1/(i+1:ℝ)) ha (by simp; positivity)
  refine ⟨u,h1,h2,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ?_ (fun i => (h2 i).le) (fun i => (h3 i).le)⟩
  simpa using (tendsto_const_nhds (x := a)).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem hit_at (C : ℝ) (y : Circle1) {t : ℝ} (ht : t ≠ 0) :
    ∃ v : ℝ, 0 < v ∧ Hit C v (y + red (v*t)) := by
  obtain ⟨w,rfl⟩ := red_onto y
  have h : ∃ z : ℤ, 0 < ((z:ℝ)-w)/t := by
    rcases lt_or_gt_of_ne ht with h|h
    · obtain ⟨z,hz⟩ := exists_int_lt w
      exact ⟨z,div_pos_of_neg_of_neg (by linarith) h⟩
    obtain ⟨z,hz⟩ := exists_int_gt w
    exact ⟨z,div_pos (by linarith) h⟩
  obtain ⟨z,hz⟩ := h
  let e := fun i : ℕ => 1/(i+1:ℝ)
  let v := fun i => ((z:ℝ)-w-e i)/t
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto v atTop (𝓝 (((z:ℝ)-w)/t)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (z:ℝ)-w)).sub he).div_const t
  have h1 := ((tendsto_const_nhds (x := C)).mul he).eventually_lt hv (by simpa using hz)
  have h2 := (((tendsto_const_nhds (x := C)).mul hv).mul he).eventually_lt_const
    (show C*(((z:ℝ)-w)/t)*0 < 1 by simp)
  obtain ⟨i,hi,hj,hk⟩ := ((hv.eventually_const_lt hz).and (h1.and h2)).exists
  refine ⟨v i,hi,e i,by unfold e; positivity,hj,hk,?_⟩
  rw [← map_add,red_eq]
  refine ⟨-z,?_⟩
  unfold v
  rw [div_mul_cancel₀ _ ht,Int.cast_neg]
  ring

theorem Safe.tor (hr : 0 < R) (hd : DenseScales R) (h : Safe R C x)
    (hx : RationalLine R x) : Tor x := by
  obtain ⟨n,hn,t,ht⟩ := hx
  let b := t/n
  let y := x-line R b
  have hy : Tor y := by
    refine ⟨n,hn,?_⟩
    unfold y b
    rw [smul_sub,line_mul,ht,mul_div_cancel₀ _ (by positivity),sub_self]
  have hv := h.1.sub (line_valid hr b)
  obtain ⟨L,hL,hc,he⟩ := hy.coprime hv
  by_cases hb : b = 0
  · have h0 : line R b = 0 := by ext1 i; simp [line,hb]
    simpa [y,h0] using hy
  obtain ⟨v,hp,hit⟩ := hit_at C (y 0) hb
  obtain ⟨u,hu,_,hl⟩ := hd.near hL hc hp
  have hl' := (red_cont.tendsto _).comp (hl.mul_const b)
  obtain ⟨i,hi⟩ := (hit.eventually hl ((tendsto_const_nhds (x := y 0)).add hl')).exists
  exfalso
  apply h.2 (u i)
  rw [show x = y+line R b from (sub_add_cancel _ _).symm,Scale.act_add,
    (u i).fixes (hu i) hv he,Scale.act_line,Pi.add_apply,line,pow_zero,div_one]
  exact hi

end ThreePrimes.Sol
