import NearZero
import Rigidity

noncomputable section
open Filter Topology Set
namespace ThreePrimes.Sol

/-- An error much smaller than R^(-i) at coordinate i disappears
at every fixed earlier coordinate. -/
theorem from_high {R : ℕ} (hr : 0 < R) {z : Space} {w : ℕ → Space}
    (hz : Valid R z) (hw : ∀ i, Valid R (w i)) {t : ℕ → ℝ}
    (ht : ∀ i, |t i| < 1/(i+1:ℝ)/(R:ℝ)^i)
    (he : ∀ i, z i = w i i + red (t i)) : Tendsto w atTop (𝓝 z) := by
  apply tendsto_pi_nhds.mpr
  intro j
  let e := fun i : ℕ => (R:ℝ)^(i-j)*t i
  have hlim : Tendsto e atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    intro i
    change |(R:ℝ)^(i-j)*t i| ≤ _
    rw [abs_mul,abs_of_pos (by positivity : 0 < (R:ℝ)^(i-j))]
    have hR : (1:ℝ) ≤ R := by exact_mod_cast hr
    calc
      _ ≤ (R:ℝ)^i * |t i| := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hR (Nat.sub_le i j)) (abs_nonneg _)
      _ ≤ _ := by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp (ht i) |>.le
  have ht' := (tendsto_const_nhds (x := z j)).sub ((red_cont.tendsto _).comp hlim)
  rw [map_zero,sub_zero] at ht'
  apply ht'.congr'
  filter_upwards [eventually_ge_atTop j] with i hi
  have hh := congrArg (fun a : Circle1 => R^(i-j) • a) (he i)
  have ha := hz.shift j (i-j)
  have hb := (hw i).shift j (i-j)
  rw [Nat.add_sub_of_le hi] at ha hb
  change R^(i-j) • z i = R^(i-j) • (w i i + red (t i)) at hh
  rw [ha,smul_add,hb,← red_mul,Nat.cast_pow] at hh
  exact sub_eq_iff_eq_add.mpr hh

theorem amplification (s : Triple) : Amplify s.base := by
  intro L hl hc z hz d hd hn ht
  let ε := fun j : ℕ => 1/(j+1:ℝ)/(s.base:ℝ)^j
  have hr := s.pos
  have he (j : ℕ) : ε j ≤ 1/(j+1:ℝ) :=
    div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast hr))
  have h (j : ℕ) : ∃ i ≥ j, Match s.base L (ε j) (offset (d i) j) (z j) := by
    have h1 : ε j ≤ 1 := (he j).trans (div_le_self (by norm_num) (by simp))
    have h2 : Tendsto (fun i => offset (d i) j) atTop (𝓝 0) :=
      tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mp ht (j+k)
    have hh := near_zero s hl hc (by unfold ε; positivity) h1
      (fun i => (hd i).offset_valid j) (fun i h => hn i ((hd i).offset_line j h)) h2
    obtain ⟨i,hi,hi'⟩ := ((eventually_ge_atTop j).and hh).exists
    exact ⟨i,hi,hi' _⟩
  choose f hf hu using h
  unfold Match at hu
  choose u t hfix hgt hlt herr hmatch using hu
  refine ⟨f,u,tendsto_atTop_mono hf tendsto_id,hfix,?_,?_⟩
  · have hlim := (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun i => (hgt i).le) (fun i => (hlt i).le.trans (add_le_add_right (he i) 1))
  apply from_high hr hz (fun i => (u i).valid (hd (f i))) herr
  intro i
  simpa only [Scale.act,offset,zero_add] using hmatch i

/-- The local theorem with no hypothesis other than the three distinct primes. -/
theorem local_law (s : Triple) : LocalLaw s.base :=
  local_of_actions s.big (dense s) (amplification s)

end ThreePrimes.Sol
