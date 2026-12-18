import PrimeMatch

noncomputable section
open Filter Topology Set
namespace ThreePrimes.Sol

variable {R L J : ℕ} {x : Space} {ε : ℝ}

theorem first_step (hx : Valid R x) (h0 : x J = 0) (hn : x ≠ 0) :
    ∃ l ≥ J, x l = 0 ∧ x (l+1) ≠ 0 := by
  classical
  have h : ∃ i, x i ≠ 0 := by
    by_contra! hh
    exact hn (funext hh)
  have hs := Nat.find_spec h
  have hl : J < Nat.find h := by
    by_contra! hh
    have ht := hx.shift (Nat.find h) (J-Nat.find h)
    rw [Nat.add_sub_of_le hh,h0,smul_zero] at ht
    exact hs ht.symm
  refine ⟨Nat.find h-1,by omega,?_,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)]⟩
  exact not_ne_iff.mp (Nat.find_min h (by omega))

def offset (x : Space) (j : ℕ) : Space := fun i => x (j+i)

theorem Valid.offset_valid (hx : Valid R x) (j : ℕ) : Valid R (offset x j) := by
  intro i
  exact (show R • x (j+(i+1)) = x (j+i) by rw [← Nat.add_assoc,hx])

theorem Valid.offset_line (hx : Valid R x) (j : ℕ) (h : OnLine R (offset x j)) :
    OnLine R x := by
  obtain ⟨t,ht⟩ := h
  have hu : R^j • offset x j = x := by
    ext1 i
    rw [Pi.smul_apply,offset,add_comm,hx.shift]
  rw [ht,line_mul] at hu
  exact ⟨_,hu.symm⟩

theorem restore_line {z : Circle1} {b : ℝ} (he1 : ε ≤ 1)
    (hb : |b| < ε/4) (h : Match R L (ε/4) (x-line R b) z) :
    Match R L ε x z := by
  obtain ⟨u,t,hu,h1,h2,ht,hz⟩ := h
  refine ⟨u,t-u.val*b,hu,h1,by linarith,?_,?_⟩
  · have hp : |u.val*b| < 2*(ε/4) := by
      rw [abs_mul,abs_of_pos (by linarith : 0 < u.val)]
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by linarith) hb (abs_nonneg _) (by norm_num)
    linarith [abs_sub t (u.val*b)]
  rw [Scale.act_sub,Scale.act_line,Pi.sub_apply,line,pow_zero,div_one] at hz
  rw [hz,map_sub]
  abel

theorem near_zero (s : Triple) (hl : 0 < L) (hc : s.base.Coprime L)
    (he : 0 < ε) (he1 : ε ≤ 1) {d : ℕ → Space} (hd : ∀ i, Valid s.base (d i))
    (hn : ∀ i, ¬ OnLine s.base (d i)) (ht : Tendsto d atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ z : Circle1, Match s.base L ε (d i) z := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (all_primes s hl hc (by positivity : 0 < ε/4))
  have hr := s.pos
  have hh : {t : ℝ | |t| < ε/4/(s.base:ℝ)^J} ∈ 𝓝 (0:ℝ) := by
    apply (isOpen_lt continuous_abs continuous_const).mem_nhds
    rw [mem_ofPred_eq,abs_zero]; positivity
  have ht0 : Tendsto (fun i => d i J) atTop (𝓝 (red 0)) := by
    rw [map_zero]
    exact tendsto_pi_nhds.mp ht J
  filter_upwards [ht0.eventually (red_open.image_mem_nhds hh)] with i hi z
  obtain ⟨t,ht',heq⟩ := hi
  let b := t*(s.base:ℝ)^J
  have hb : |b| < ε/4 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (s.base:ℝ)^J)]
    exact (lt_div_iff₀ (by positivity)).mp ht'
  have hx := (hd i).sub (line_valid hr b)
  have hz : (d i-line s.base b) J = 0 := by
    rw [Pi.sub_apply,line,show b/(s.base:ℝ)^J = t by unfold b; field_simp,heq,sub_self]
  obtain ⟨l,hl',hx0,hx1⟩ := first_step hx hz (fun h => hn i ⟨b,sub_eq_zero.mp h⟩)
  exact restore_line he1 hb (hJ l hl' _ hx hx0 hx1 z)

end ThreePrimes.Sol
