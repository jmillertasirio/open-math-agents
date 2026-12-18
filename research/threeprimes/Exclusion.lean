import Axis

noncomputable section
open Filter Topology Set
namespace ThreePrimes.Sol

variable {C r : ℝ} {z : Circle1} {R : ℕ} {x : Space}

def Hit (C r : ℝ) (z : Circle1) :=
  ∃ e : ℝ, 0 < e ∧ C*e < r ∧ C*r*e < 1 ∧ red (-e) = z

def Safe (R : ℕ) (C : ℝ) (x : Space) :=
  Valid R x ∧ ∀ u : Scale R, ¬ Hit C u.val (u.act x 0)

def Killed (R : ℕ) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ D : ℕ, 0 < D ∧ ∀ x, Safe R C x → D • x = 0

theorem Hit.eventually {a : ℕ → ℝ} {b : ℕ → Circle1} (h : Hit C r z)
    (ha : Tendsto a atTop (𝓝 r)) (hb : Tendsto b atTop (𝓝 z)) :
    ∀ᶠ i in atTop, Hit C (a i) (b i) := by
  obtain ⟨e,he,h1,h2,rfl⟩ := h
  let V : Set (ℝ × ℝ) := {v | 0 < v.2 ∧ C*v.2 < v.1 ∧ C*v.1*v.2 < 1}
  have hv : V ∈ 𝓝 (r,e) := by
    have h0 : Tendsto (@Prod.snd ℝ ℝ) (𝓝 (r,e)) (𝓝 e) := continuous_snd.tendsto _
    have hf : Tendsto (@Prod.fst ℝ ℝ) (𝓝 (r,e)) (𝓝 r) := continuous_fst.tendsto _
    exact (h0.eventually_const_lt he).and ((tendsto_const_nhds.mul h0 |>.eventually_lt hf h1).and
      (((tendsto_const_nhds.mul hf).mul h0).eventually_lt_const h2))
  have hid : IsOpenMap (id : ℝ → ℝ) := by intro s hs; simpa
  have ho := hid.prodMap (red_open.comp (isOpenMap_neg ℝ))
  filter_upwards [(ha.prodMk_nhds hb).eventually (ho.image_mem_nhds hv)] with i hi
  obtain ⟨⟨w,t⟩,ht,hw⟩ := hi
  obtain ⟨rfl',ht'⟩ := Prod.mk.inj hw
  exact ⟨t,ht.1,rfl' ▸ ht.2.1,by rw [← rfl']; exact ht.2.2,ht'⟩

theorem Safe.stable {v : ℕ → Scale R} {w : ℕ → Space} (hw : ∀ i, Safe R C (w i))
    (hv : Tendsto (fun i => (v i).val) atTop (𝓝 1))
    (hx : Tendsto (fun i => (v i).act (w i)) atTop (𝓝 x)) : Safe R C x := by
  refine ⟨Valid.limit hx (fun i => (v i).valid (hw i).1),?_⟩
  intro u h
  have ha : Tendsto (fun i => (u.prod (v i)).val) atTop (𝓝 u.val) := by
    simpa only [Scale.val_prod,mul_one] using (tendsto_const_nhds (x := u.val)).mul hv
  have hb : Tendsto (fun i => (u.prod (v i)).act (w i) 0) atTop (𝓝 (u.act x 0)) := by
    simp only [Scale.act_prod]
    exact tendsto_pi_nhds.mp ((u.act_cont.tendsto _).comp hx) 0
  obtain ⟨i,hi⟩ := (h.eventually ha hb).exists
  exact (hw i).2 _ hi

theorem Safe.limit {w : ℕ → Space} (hw : ∀ i, Safe R C (w i))
    (hx : Tendsto w atTop (𝓝 x)) : Safe R C x := by
  apply Safe.stable (v := fun _ => Scale.unit R) hw
  · simp [Scale.unit,Scale.val]
  rw [show (fun i => (Scale.unit R).act (w i)) = w from by
    ext1 i; ext1 j; simp [Scale.unit,Scale.act]]
  exact hx

theorem Safe.base (h : Safe R C x) : ¬ Hit C 1 (x 0) := by
  simpa [Scale.unit,Scale.val,Scale.act] using h.2 (Scale.unit R)

end ThreePrimes.Sol
