import Progressions
import CompactLaw

noncomputable section
open Filter Topology Set
namespace ThreePrimes.Sol

variable {R : ℕ} {x y : Space} {C : ℝ}

theorem isolate (hr : 0 < R) (am : Amplify R) (hy : Tor y) (hy' : Valid R y)
    {w : ℕ → Space} (hw : ∀ i, Valid R (w i)) (ht : Tendsto w atTop (𝓝 y))
    (hn : ∀ i, ¬ OnLine R (w i-y)) (C : ℝ) :
    ∃ (f : ℕ → ℕ) (u : ℕ → Scale R) (b : Space), Tendsto f atTop atTop ∧
      Tendsto (fun i => (u i).val) atTop (𝓝 1) ∧
      Tendsto (fun i => (u i).act (w (f i))) atTop (𝓝 b) ∧ Hit C 1 (b 0) := by
  obtain ⟨L,hl,hc,he⟩ := hy.coprime hy'
  obtain ⟨a,z,ha,hg,_,hz,_,hz0⟩ := step_point hr C
  obtain ⟨j,_,hit⟩ := grid_hit ha hg (y 0)
  have hvalid : Valid R (j • z) := by
    intro i
    simp only [Pi.smul_apply,smul_comm R j,hz i]
  have hd := ht.sub (tendsto_const_nhds (x := y))
  rw [sub_self] at hd
  obtain ⟨f,u,hf,hu,ht',ht''⟩ := am L hl hc _ hvalid (fun i => w i-y)
    (fun i => (hw i).sub hy') hn hd
  refine ⟨f,u,y+j • z,hf,ht',?_,by simpa [hz0] using hit⟩
  have hh := (tendsto_const_nhds (x := y)).add ht''
  simp only [Scale.act_sub,fun i => (u i).fixes (hu i) hy' he,add_sub_cancel] at hh
  exact hh

theorem Safe.torsion (hr : 0 < R) (hd : DenseScales R) (am : Amplify R)
    (hx : Safe R C x) : Tor x := by
  obtain ⟨L,y,h,hy⟩ := reach_torsion hr hd am hx
  have hvy := (h.safe hx).1
  obtain ⟨v,_,hv,ht⟩ := h
  by_contra hn
  obtain ⟨f,u,b,hf,hu,hw,hit⟩ := isolate hr am hy hvy
    (fun i => (v i).valid hx.1) ht
    (fun i he => hn (hx.tor hr hd (rational_of_tor hr hx.1 (v i) hy he))) C
  have he : Safe R C b := by
    apply Safe.stable (v := fun i => (u i).prod (v (f i))) (w := fun _ => x) (fun _ => hx)
    · have tmp := hu.mul (hv.comp hf)
      rw [one_mul] at tmp
      simp only [Scale.val_prod]
      exact tmp
    simpa only [Scale.act_prod] using hw
  exact he.base hit

theorem killed (hr : 1 < R) (hd : DenseScales R) (am : Amplify R) : Killed R := by
  intro C _
  have hr' : 0 < R := by omega
  by_contra! h
  choose w hw hn using fun i : ℕ => h i.factorial (Nat.factorial_pos i)
  obtain ⟨y,f,hf,ht⟩ := CompactSpace.tendsto_subseq w
  have hy : Safe R C y := Safe.limit (fun i => hw (f i)) ht
  have htory := hy.torsion hr' hd am
  obtain ⟨a,ha,he⟩ := htory
  let g := fun i => f (i+a)
  have hx : ∀ i, ¬ OnLine R (w (g i)-y) := by
    intro i hi
    have hb := (((hw (g i)).torsion hr' hd am).sub ⟨a,ha,he⟩).onLine hr hi
    apply hn (g i)
    rw [sub_eq_zero.mp hb]
    obtain ⟨k,hk⟩ := Nat.dvd_factorial ha ((Nat.le_add_left a i).trans (hf.id_le (i+a)))
    rw [hk,mul_comm a,mul_smul,he,smul_zero]
  have hlim : Tendsto (fun i => w (g i)) atTop (𝓝 y) := ht.comp (tendsto_add_atTop_nat a)
  obtain ⟨j,u,b,_,hu,ht',hit⟩ := isolate hr' am ⟨a,ha,he⟩ hy.1
    (fun i => (hw (g i)).1) hlim hx C
  exact (Safe.stable (fun i => hw (g (j i))) hu ht').base hit

theorem local_of_actions (hr : 1 < R) (hd : DenseScales R) (am : Amplify R) : LocalLaw R :=
  local_of_killed (by omega) (killed hr hd am)

end ThreePrimes.Sol
