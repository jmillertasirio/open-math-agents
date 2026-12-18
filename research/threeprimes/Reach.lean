import LineEscape

noncomputable section
open Filter Topology Set
namespace ThreePrimes.Sol

variable {R L : ℕ} {C : ℝ} {x y z w : Space}

def Reach (R L : ℕ) (x y : Space) :=
  ∃ v : ℕ → Scale R, (∀ i, (v i).Fix L) ∧ Tendsto (fun i => (v i).val) atTop (𝓝 1) ∧
    Tendsto (fun i => (v i).act x) atTop (𝓝 y)

theorem Scale.prod_fix {u v : Scale R} (hu : u.Fix L) (hv : v.Fix L) : (u.prod v).Fix L := by
  simp only [Fix,prod,pow_add]
  exact Nat.ModEq.mul hu hv

theorem Reach.refl (R L : ℕ) (x : Space) : Reach R L x x := by
  refine ⟨fun _ => Scale.unit R,fun _ => by simp [Scale.Fix,Scale.unit,Nat.ModEq],?_,?_⟩
  · simp [Scale.unit,Scale.val]
  have he : (Scale.unit R).act x = x := by ext1 j; simp [Scale.unit,Scale.act]
  simp [he]

theorem Reach.safe (h : Reach R L x y) (hx : Safe R C x) : Safe R C y := by
  obtain ⟨v,_,hv,he⟩ := h
  exact Safe.stable (w := fun _ => x) (fun _ => hx) hv he

theorem Reach.add (h : Reach R L x y) (hz : Valid R z) (he : L • z = 0) :
    Reach R L (x+z) (y+z) := by
  obtain ⟨v,hf,hv,hw⟩ := h
  refine ⟨v,hf,hv,?_⟩
  simp only [Scale.act_add,fun i => (v i).fixes (hf i) hz he]
  exact hw.add tendsto_const_nhds

theorem Reach.trans (h : Reach R L x y) (h' : Reach R L y z) : Reach R L x z := by
  obtain ⟨u,hu,ha,hb⟩ := h
  obtain ⟨v,hv,hc,hd⟩ := h'
  let S := {p : ℝ × Space | ∃ a : Scale R, a.Fix L ∧ (a.val,a.act x) = p}
  have hi (i : ℕ) : ((v i).val,(v i).act y) ∈ closure S := by
    have ht := ((tendsto_const_nhds (x := (v i).val)).mul ha).prodMk_nhds
      (((v i).act_cont.tendsto _).comp hb)
    rw [mul_one] at ht
    apply mem_closure_of_tendsto ht
    exact Eventually.of_forall fun j =>
      ⟨(v i).prod (u j),Scale.prod_fix (hv i) (hu j),by rw [Scale.val_prod,Scale.act_prod]; rfl⟩
  have he : ((1:ℝ),z) ∈ closure S := isClosed_closure.mem_of_tendsto
    (hc.prodMk_nhds hd) (Eventually.of_forall hi)
  obtain ⟨a,ha',ht⟩ := mem_closure_iff_seq_limit.mp he
  change ∀ i, ∃ b : Scale R, b.Fix L ∧ (b.val,b.act x) = a i at ha'
  choose b hb' he' using ha'
  rw [show a = fun i => ((b i).val,(b i).act x) from funext fun i => (he' i).symm] at ht
  exact ⟨b,hb',ht.fst_nhds,ht.snd_nhds⟩

/-- A nonrational point has two near-identity limits with any prescribed difference. -/
theorem split_limits (hr : 0 < R) (hd : DenseScales R) (am : Amplify R)
    (hl : 0 < L) (hc : R.Coprime L) (hx : Valid R x) (hn : ¬ RationalLine R x)
    (hz : Valid R z) : ∃ y, Reach R L x y ∧ Reach R L x (y+z) := by
  obtain ⟨u,hu,hgt,hv⟩ := hd.near hl hc (by norm_num : (0:ℝ) < 1)
  obtain ⟨b,f,hf,ht⟩ := CompactSpace.tendsto_subseq (fun i => (u i).act x)
  have hs : Reach R L x b := ⟨u ∘ f,fun i => hu _,hv.comp hf.tendsto_atTop,ht⟩
  have ha : ∀ᶠ i in atTop, ¬ OnLine R ((u i).act x-b) := by
    by_cases hh : ∃ j, OnLine R ((u j).act x-b)
    · obtain ⟨j,hj⟩ := hh
      filter_upwards [hv.eventually_lt_const (hgt j)] with i hi h
      apply hn (rational_of_diff hr hx (u j) (u i) hi _)
      obtain ⟨a,ha⟩ := hj
      obtain ⟨c,hc'⟩ := h
      exact ⟨a-c,by rw [← line_sub,← ha,← hc',sub_sub_sub_cancel_right]⟩
    exact Eventually.of_forall fun i hi => hh ⟨i,hi⟩
  obtain ⟨n,hn'⟩ := eventually_atTop.1 (hf.tendsto_atTop.eventually ha)
  let g := fun i => f (i+n)
  have tg := hf.tendsto_atTop.comp (tendsto_add_atTop_nat n)
  have tb : Tendsto (fun i => (u (g i)).act x) atTop (𝓝 b) :=
    ht.comp (tendsto_add_atTop_nat n)
  have hb : Valid R b := Valid.limit ht (fun i => (u (f i)).valid hx)
  let d := fun i => (u (g i)).act x-b
  have td : Tendsto d atTop (𝓝 0) := by
    simpa [d] using tb.sub (tendsto_const_nhds (x := b))
  obtain ⟨k,v,hk,hv',tv,tw⟩ := am L hl hc z hz d
    (fun i => ((u _).valid hx).sub hb) (fun i => hn' _ (Nat.le_add_left n i)) td
  obtain ⟨w,r,hr',tr⟩ := CompactSpace.tendsto_subseq (fun i => (v i).act b)
  have ar := hr'.tendsto_atTop
  refine ⟨w,hs.trans ⟨v ∘ r,fun i => hv' _,tv.comp ar,tr⟩,?_⟩
  refine ⟨fun i => (v (r i)).prod (u (g (k (r i)))),
    fun i => Scale.prod_fix (hv' _) (hu _),?_,?_⟩
  · have tmp := (tv.comp ar).mul (hv.comp (tg.comp (hk.comp ar)))
    rw [mul_one] at tmp
    simp only [Scale.val_prod]
    exact tmp
  have hlim := tr.add (tw.comp ar)
  simp only [Function.comp_def,d,Scale.act_sub,add_sub_cancel] at hlim
  simpa only [Scale.act_prod] using hlim

end ThreePrimes.Sol
