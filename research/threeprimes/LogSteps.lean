import Axis

noncomputable section
open Filter Topology Set
namespace ThreePrimes.Sol

variable {A B ε : ℝ}

/-- Recurrence in a circle gives close positive multiples. -/
theorem close_multiples (ha : 0 < A) (hb : 0 < B) (he : 0 < ε) :
    ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ |n*A-k*B| < ε := by
  let z := fun i : ℕ => red (i*A/B)
  obtain ⟨b,f,hf,h⟩ := CompactSpace.tendsto_subseq z
  have ht := (h.comp (tendsto_add_atTop_nat 1)).sub h
  rw [sub_self,← map_zero red] at ht
  have hs : {x : ℝ | |x| < min A ε / B} ∈ 𝓝 (0:ℝ) := by
    apply (isOpen_lt continuous_abs continuous_const).mem_nhds
    simpa using div_pos (lt_min ha he) hb
  obtain ⟨i,x,hx,hx'⟩ := (ht.eventually (red_open.image_mem_nhds hs)).exists
  let n := f (i+1) - f i
  have hf' := hf (show i < i+1 by omega)
  have hn : 0 < n := by unfold n; omega
  have hx'' : red x = red (n*A/B) := by
    change red x = red (f (i+1)*A/B) - red (f i*A/B) at hx'
    rw [hx',← map_sub]
    unfold n
    rw [Nat.cast_sub hf'.le]
    congr 1
    ring
  obtain ⟨k,hk⟩ := (red_eq _ _).mp hx''.symm
  have hbx : |x*B| < min A ε := by
    rw [abs_mul,abs_of_pos hb]
    exact (lt_div_iff₀ hb).mp hx
  have heq : (n:ℝ)*A-k*B = x*B := by
    have := (div_eq_iff hb.ne').mp (show (n:ℝ)*A/B = k+x by linarith)
    linarith
  have hp : 0 < k := by
    have hu : A ≤ n*A := le_mul_of_one_le_left ha.le (by exact_mod_cast hn)
    have hp' : 0 < (k:ℝ)*B := by linarith [(abs_lt.mp (lt_min_iff.mp hbx).1).2]
    exact_mod_cast pos_of_mul_pos_left hp' hb.le
  refine ⟨n,k.toNat,hn,by omega,?_⟩
  rw [show (k.toNat:ℝ) = k by exact_mod_cast Int.toNat_of_nonneg hp.le,heq]
  exact (lt_min_iff.mp hbx).2

theorem interpolation (ha : 0 < A) (hb : A < B) (he : B-A < ε) :
    ∀ᶠ t : ℝ in atTop, ∃ i j : ℕ, t < i*A+j*B ∧ i*A+j*B < t+ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (A/(B-A))
  filter_upwards [eventually_ge_atTop ((N:ℝ)*A)] with t ht
  let n := ⌊t/A⌋₊
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hn : N ≤ n := Nat.le_floor ((le_div_iff₀ ha).mpr ht)
  have h1 : (n:ℝ)*A ≤ t := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
  have h2 : t < ((n:ℝ)+1)*A := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have h3 : A < n*(B-A) := (div_lt_iff₀ (by linarith)).mp
    (hN.trans_le (by exact_mod_cast hn))
  let j := ⌊(t-n*A)/(B-A)⌋₊+1
  have hj : j ≤ n := Nat.succ_le_of_lt (Nat.floor_lt
    (div_nonneg (by linarith) (by linarith)) |>.mpr ((div_lt_iff₀ (by linarith)).mpr (by linarith)))
  have h4 := (div_lt_iff₀ (sub_pos.mpr hb)).mp (Nat.lt_floor_add_one ((t-n*A)/(B-A)))
  have h5 := (le_div_iff₀ (sub_pos.mpr hb)).mp
    (Nat.floor_le (div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hb.le)))
  refine ⟨n-j,j,?_⟩
  rw [Nat.cast_sub hj]
  unfold j
  push_cast
  constructor <;> linarith

theorem log_steps (ha : 0 < A) (hb : 0 < B) (he : 0 < ε)
    (hind : ∀ n k : ℕ, 0 < n → 0 < k → n*A ≠ k*B) :
    ∀ᶠ t : ℝ in atTop, ∃ i j : ℕ, t < i*A+j*B ∧ i*A+j*B < t+ε := by
  obtain ⟨n,k,hn,hk,h⟩ := close_multiples ha hb he
  rcases lt_or_gt_of_ne (hind n k hn hk) with h1|h1
  · filter_upwards [interpolation (by positivity) h1 (by linarith [(abs_lt.mp h).1] :
      (k:ℝ)*B-n*A < ε)] with t ht
    obtain ⟨i,j,hi,hj⟩ := ht
    refine ⟨i*n,j*k,?_⟩
    push_cast
    constructor <;> linarith
  filter_upwards [interpolation (by positivity) h1 (abs_lt.mp h).2] with t ht
  obtain ⟨i,j,hi,hj⟩ := ht
  refine ⟨j*n,i*k,?_⟩
  push_cast
  constructor <;> linarith

end ThreePrimes.Sol
