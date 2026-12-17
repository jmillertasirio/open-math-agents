import Layers

/-!
# Prescribing a factor of the practical summand

Use a common factor c throughout the smooth-period calculation. A multiple
of c is admitted once the smooth part by itself can absorb c.
-/
namespace PentagonalTail
namespace Factor
open OMA.S_oeis_a373421 OMA.R_oeis_a373421_R1_H2_R2.PracticalPentagonal

/-- A representation with a practical multiple of c. -/
def Represents (n c : ℕ) : Prop :=
  ∃ m k : ℕ, IsPractical m ∧ c ∣ m ∧ m + polygonal k = n

theorem Represents.forget {n c : ℕ} (h : Represents n c) : IsRepresentable n := by
  obtain ⟨m,k,hm,_,he⟩ := h
  exact ⟨m,k,hm,he⟩

/-- Keep the prescribed index class and the common divisor of all the periods. -/
def Realizes (n c r : ℕ) : Prop :=
  ∃ m k : ℕ, IsPractical m ∧ 162*c ∣ m ∧ m + polygonal k = n ∧ k ≡ r [MOD c]

theorem Realizes.forget {n c r : ℕ} (h : Realizes n c r) : Represents n c := by
  obtain ⟨m,k,hm,hd,he,_⟩ := h
  exact ⟨m,k,hm,(dvd_mul_left _ _).trans hd,he⟩

theorem Realizes.transfer {n c r s : ℕ} (h : Realizes n c r) (he : r ≡ s [MOD c]) :
    Realizes n c s := by
  obtain ⟨m,k,hm,hd,hk,hr⟩ := h
  exact ⟨m,k,hm,hd,hk,hr.trans he⟩

def Roots (n K c X : ℕ) : Prop :=
  ∀ a b : ℕ, c*(2^a*3^b) ≤ 4*K → polygonal (K+X) ≡ n [MOD c*(2^a*3^b)]

/-- At all sizes used below, a practical smooth part can absorb c. -/
def Supported (K c : ℕ) : Prop :=
  ∀ t, IsPractical t → K ≤ 1330*(c*t) → IsPractical (c*t)

theorem supported {K c : ℕ} (hc : 0 < c) (hk : 1330*c*c ≤ K) : Supported K c := by
  intro t ht h
  rw [Nat.mul_assoc] at hk
  have he := Nat.le_of_mul_le_mul_left
    (Nat.le_of_mul_le_mul_left (hk.trans h) (by decide : 0 < 1330)) hc
  have ht' : t ≤ ∑ d ∈ t.divisors,d :=
    Finset.single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl _,ht.1.ne'⟩)
  rw [Nat.mul_comm]
  exact practical_mul ht hc (by omega)

theorem common {a b c : ℕ} (ha : 1 ≤ a) (hb : 4 ≤ b) : 162*c ∣ c*(2^a*3^b) := by
  rw [Nat.mul_comm 162,show 162 = (2:ℕ)^1*3^4 by decide]
  exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul (pow_dvd_pow 2 ha) (pow_dvd_pow 3 hb))

def Admits (c m : ℕ) : Prop :=
  ∃ a b : ℕ, 6 ≤ a ∧ 4 ≤ b ∧ IsPractical m ∧ m = c*(2^a*3^b)

theorem available {c m : ℕ} (hc : 0 < c) (hm : Admits c m) :
    IsPractical m ∧ 162*c ∣ m ∧ 147*m ≤ 50*∑ d ∈ m.divisors,d := by
  obtain ⟨a,b,ha,hb,hc',rfl⟩ := hm
  let s := 2^a*3^b
  have hs : IsPractical s := practical_smooth _ _ (by omega)
  have hd : 147*s ≤ 50*∑ d ∈ s.divisors, d := sigma_large a b ha hb
  refine ⟨hc',common (by omega) hb,?_⟩
  have ht := sigma_mul_lower c s hc hs.1
  have h := Nat.mul_le_mul_left c hd
  change 147*(c*s) ≤ 50*∑ d ∈ (c*s).divisors, d
  nlinarith only [ht,h]

theorem of_capacity {n K c X m k : ℕ} (hc : 0 < c) (hx : Roots n K c X)
    (hm : Admits c m) (hu : m ≤ 4*K) (hr : k ≡ K+X [MOD 2*m]) (hk : polygonal k < n)
    (hsize : 50*(n-polygonal k) ≤ 147*m^2) : Realizes n c (K+X) := by
  obtain ⟨hp,hc',hs⟩ := available hc hm
  obtain ⟨a,b,_,_,_,he⟩ := hm
  have hmod : polygonal (K+X) ≡ n [MOD m] := by rw [he] at hu ⊢; exact hx a b hu
  obtain ⟨u,heq⟩ := (Nat.modEq_iff_dvd' hk.le).mp ((poly_mod hr).trans hmod)
  have ht := Nat.mul_le_mul_left m hs
  have hprod : 50*(m*u) ≤ 50*(m*(∑ d ∈ m.divisors,d)) := by
    rw [← heq]
    nlinarith only [hsize,ht]
  have hv := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hprod (by decide)) hp.1
  have hu' : 0 < u := by
    by_contra! h
    rw [show u=0 by omega, mul_zero] at heq
    omega
  exact ⟨m*u,k,practical_mul hp hu' (by omega),dvd_mul_of_dvd_left hc' _,by omega,
    hr.of_dvd (dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans hc') _)⟩

theorem restriction {n K c X m D : ℕ} (hb : Boundary n K) (hc : 0 < c)
    (hx : Roots n K c X) (bad : ¬Realizes n c (K+X)) (hm : Admits c m)
    (hu : m ≤ 4*K) (hd : D ≤ K) (hs : 5*K ≤ 7*m ∨ 50*K*D ≤ 49*m^2) :
    X%(2*m) + D < 2*m := by
  have hp : 0 < m := (available hc hm).1.1
  have hr := Nat.mod_lt X (show 0 < 2*m by omega)
  by_contra! hl
  have hle : 2*m ≤ K + X%(2*m) := by omega
  let k := K + X%(2*m) - 2*m
  have hk : k < K := by dsimp [k]; omega
  have hkd : K-k ≤ D := by dsimp [k]; omega
  have hcong : k ≡ K+X [MOD 2*m] := by
    have ht : k ≡ K+X%(2*m) [MOD 2*m] := (Nat.mod_eq_sub_mod hle).symm
    exact ht.trans ((Nat.mod_modEq X _).add_left K)
  apply bad
  apply of_capacity hc hx hm hu hcong (hb.2.2 k hk)
  rcases hs with h | h
  · have ht := twice_add K
    have hf := Nat.pow_le_pow_left h 2
    have hn := hb.2.1
    nlinarith only [ht,hf,hn,Nat.sub_le n (polygonal k),Nat.zero_le K]
  · have ht := (small_from_boundary hb hk).trans (Nat.mul_le_mul_left (3*K) hkd)
    nlinarith only [ht,h]

def Frame (K c u : ℕ) : Prop :=
  (∃ a b : ℕ, 6 ≤ a ∧ 4 ≤ b ∧ u = 2^a*3^b) ∧
  13*unitSize*(c*u) ≤ 20*K ∧ 10*K ≤ 7*unitSize*(c*u)

theorem frame_pos {K c u : ℕ} (s : Frame K c u) : 0 < u := by
  obtain ⟨a,b,_,_,rfl⟩ := s.1
  positivity

/-- Since c times the smooth part is large, the smooth part can absorb c. -/
theorem modulus {K c u i j : ℕ} (hs : Supported K c)
    (s : Frame K c u) (hi : i ≤ 98) (hj : j ≤ 5) :
    ∃ m, c*u*(period i/2^j) = 2*m ∧ m ≤ 4*K ∧ Admits c m := by
  obtain ⟨⟨a,b,ha,hb,he⟩,hlo,hhi⟩ := s
  obtain ⟨hx,hl,hu,_⟩ := period_spec hi
  let t := 2^(a+(exponent i-j-1))*3^(b+i)
  have h : c*u*(period i/2^j) = 2*(c*t) := by
    rw [he,halve_eq i j hi hj,
        show exponent i-j = exponent i-j-1+1 by omega,pow_succ']
    dsimp [t]
    rw [pow_add,pow_add]
    ring
  have hu' := (Nat.div_le_self (period i) (2^j)).trans hu.le
  have ht := Nat.mul_le_mul_left (c*u) hu'
  rw [h,show c*u*(2*unitSize) = 2*(unitSize*(c*u)) by ring] at ht
  rw [Nat.mul_assoc] at hlo hhi
  have hle : c*t ≤ 4*K := by omega
  have hz : unitSize ≤ 32*(period i / 2^j) := by
    have hp : 2^j * (period i / 2^j) = period i := by
      rw [halve_eq i j hi hj, ← Nat.mul_assoc, ← pow_add,
        Nat.add_sub_of_le (by omega : j ≤ exponent i)]
      rfl
    exact hl.trans (hp.symm.trans_le (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < 2) hj)))
  have hv := Nat.mul_le_mul_left (c*u) hz
  rw [Nat.mul_left_comm (c*u) 32,h,Nat.mul_comm (c*u) unitSize] at hv
  have hct : IsPractical (c*t) := hs _ (practical_smooth _ _ (by omega)) (by omega)
  exact ⟨c*t,h,hle,_,_,ha.trans (Nat.le_add_right _ _),
    hb.trans (Nat.le_add_right _ _),hct,rfl⟩
end Factor
end PentagonalTail
