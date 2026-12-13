import Reduction
import Square

/-!
# Consequences of the two norm arguments for OEIS A377224

The square completion and the exceptional value below are from
@chenran818's oeis-a377224.R2, crediting @jared-jasinski's R1.
All of the following theorems are unconditional.
-/

namespace FiveWays

open OMA.R_oeis_a377224_R2_H3_R1.Quinary OMA.S_oeis_a377224

open Int

-- The following elementary completion lemmas are reused from
-- oeis-a377224.R1 by @jared-jasinski, with thanks.
private lemma even_mul_five_add_one (t : ℤ) : 2 * (t * (5 * t + 1) / 2) = t * (5 * t + 1) := by
  have h : (t * (5 * t + 1)) % 2 = 0 := by
    set q := t / 2
    have ht : t = 2 * q ∨ t = 2 * q + 1 := by omega
    rcases ht with h0 | h1
    · rw [h0]; ring_nf; omega
    · rw [h1]; ring_nf; omega
  omega

private lemma term_nonneg_or_ge_two (t : ℤ) :
    t * (5 * t + 1) / 2 = 0 ∨ 2 ≤ t * (5 * t + 1) / 2 := by
  have hev := even_mul_five_add_one t
  by_cases h0 : t = 0
  · left; subst h0; norm_num
  · right
    have h4 : 4 ≤ t * (5 * t + 1) := by
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · nlinarith
      · nlinarith
    omega

private lemma not_rep_one : ¬ OMA.S_oeis_a377224.IsRepresentable 1 := by
  rintro ⟨x, y, z, h⟩
  have hx := term_nonneg_or_ge_two x
  have hy := term_nonneg_or_ge_two y
  have hz := term_nonneg_or_ge_two z
  have hxe := even_mul_five_add_one x
  have h1 : (1 : ℕ) = (1 : ℤ) := rfl
  omega

private lemma sq_of_odd_mod5 (t : ℤ) (h2 : t % 2 = 1) (h5 : t % 5 = 1 ∨ t % 5 = 4) :
    ∃ r : ℤ, (10 * r + 1) ^ 2 = t ^ 2 := by
  rcases h5 with h5 | h5
  · refine ⟨(t - 1) / 10, ?_⟩
    have : 10 * ((t - 1) / 10) + 1 = t := by omega
    rw [this]
  · refine ⟨(-t - 1) / 10, ?_⟩
    have : 10 * ((-t - 1) / 10) + 1 = -t := by omega
    rw [this]; ring

private lemma rep_of_two_sq_sum (n : ℕ) (u v w : ℤ)
    (heq : 2 * u ^ 2 + v ^ 2 + w ^ 2 = 40 * (n : ℤ) + 4)
    (hu2 : u % 2 = 1) (hv2 : v % 2 = 1) (hw2 : w % 2 = 1)
    (hu5 : u % 5 = 1 ∨ u % 5 = 4)
    (hv5 : v % 5 = 1 ∨ v % 5 = 4)
    (hw5 : w % 5 = 1 ∨ w % 5 = 4) :
    OMA.S_oeis_a377224.IsRepresentable n := by
  obtain ⟨x, hx⟩ := sq_of_odd_mod5 u hu2 hu5
  obtain ⟨y, hy⟩ := sq_of_odd_mod5 v hv2 hv5
  obtain ⟨z, hz⟩ := sq_of_odd_mod5 w hw2 hw5
  refine ⟨x, y, z, ?_⟩
  have hy2 := even_mul_five_add_one y
  have hz2 := even_mul_five_add_one z
  have h40 : 2 * (10 * x + 1) ^ 2 + (10 * y + 1) ^ 2 + (10 * z + 1) ^ 2 = 40 * (n : ℤ) + 4 := by
    rw [hx, hy, hz, heq]
  linarith

private lemma sq_mod5_of_sum_eq_two (y z : ℤ) (h : (y ^ 2 + z ^ 2) % 5 = 2) :
    (y % 5 = 1 ∨ y % 5 = 4) ∧ (z % 5 = 1 ∨ z % 5 = 4) := by
  set qy := y / 5
  set qz := z / 5
  set ry := y % 5
  set rz := z % 5
  have hy : y = 5 * qy + ry := by omega
  have hz : z = 5 * qz + rz := by omega
  have hmod : (ry ^ 2 + rz ^ 2) % 5 = 2 := by
    have hdiff : y ^ 2 + z ^ 2 - (ry ^ 2 + rz ^ 2) =
        5 * (5 * qy ^ 2 + 2 * qy * ry + 5 * qz ^ 2 + 2 * qz * rz) := by
      rw [hy, hz]; ring
    omega
  have hy0 : 0 ≤ ry := by omega
  have hy5 : ry < 5 := by omega
  have hz0 : 0 ≤ rz := by omega
  have hz5 : rz < 5 := by omega
  interval_cases ry <;> interval_cases rz <;> omega

private lemma parity_sum_three_sq (a b c : ℤ) (h : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 2) :
    (a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 1) ∨
    (a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 1) ∨
    (a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 0) := by
  set qa := a / 2
  set qb := b / 2
  set qc := c / 2
  set ra := a % 2
  set rb := b % 2
  set rc := c % 2
  have ha : a = 2 * qa + ra := by omega
  have hb : b = 2 * qb + rb := by omega
  have hc : c = 2 * qc + rc := by omega
  have hmod : (ra ^ 2 + rb ^ 2 + rc ^ 2) % 4 = 2 := by
    have hdiff : a ^ 2 + b ^ 2 + c ^ 2 - (ra ^ 2 + rb ^ 2 + rc ^ 2) =
        4 * (qa ^ 2 + qa * ra + qb ^ 2 + qb * rb + qc ^ 2 + qc * rc) := by
      rw [ha, hb, hc]; ring
    omega
  have ha0 : 0 ≤ ra := by omega
  have ha2 : ra < 2 := by omega
  have hb0 : 0 ≤ rb := by omega
  have hb2 : rb < 2 := by omega
  have hc0 : 0 ≤ rc := by omega
  have hc2 : rc < 2 := by omega
  interval_cases ra <;> interval_cases rb <;> interval_cases rc <;> omega

private lemma rep_of_form (n : ℕ) (k y z : ℤ)
    (heq : 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2) :
    OMA.S_oeis_a377224.IsRepresentable n := by
  have h5 : (y ^ 2 + z ^ 2) % 5 = 2 := by omega
  obtain ⟨hy5, hz5⟩ := sq_mod5_of_sum_eq_two y z h5
  have h4 : ((5 * k) ^ 2 + y ^ 2 + z ^ 2) % 4 = 2 := by
    have : (5 * k) ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by linarith
    omega
  rcases parity_sum_three_sq (5 * k) y z h4 with ⟨hk2, hy2, hz2⟩ | ⟨hk2, hy2, hz2⟩ | ⟨hk2, hy2, hz2⟩
  · exact rep_of_two_sq_sum n y (5 * k + z) (5 * k - z) (by linarith) hy2 (by omega) (by omega)
      hy5 (by omega) (by omega)
  · exact rep_of_two_sq_sum n z (5 * k + y) (5 * k - y) (by linarith) hz2 (by omega) (by omega)
      hz5 (by omega) (by omega)
  · exact rep_of_two_sq_sum n y (5 * k + z) (5 * k - z) (by linarith) hy2 (by omega) (by omega)
      hy5 (by omega) (by omega)

theorem ordered (n : ℕ) (h : IsRepresentable n) :
    ∃ x y z : ℤ, y*(5*y+1)≤z*(5*z+1) ∧
      x*(5*x+1)+y*(5*y+1)/2+z*(5*z+1)/2=n := by
  obtain ⟨x,y,z,he⟩ := h
  rcases le_total (y*(5*y+1)) (z*(5*z+1)) with a|a
  · exact ⟨x,y,z,a,he⟩
  exact ⟨x,z,y,a,by omega⟩

theorem billion (n : ℕ) (le : n≤1000000000) : IsRepresentable n ↔ n≠1 := by
  constructor
  · intro h e; subst n; exact not_rep_one h
  intro ne
  obtain ⟨k,y,z,h⟩ := checked n le ne
  exact rep_of_form _ _ _ _ h

theorem nonsquarefree (n : ℕ) (hs : ¬Squarefree (20*n+2)) : IsRepresentable n := by
  obtain ⟨k,y,z,h⟩ := FiveSquare.divisible _ (by omega) (by omega) hs
  apply rep_of_form n k y z
  push_cast at h
  exact h

def root (n p : ℕ) := ∃ x : ZMod p, x≠0 ∧ x^2 = -((20*n+2:ℕ):ZMod p)

def primes : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61]
def goodPairs : List (ℕ × ℕ) := [(11,13),(11,17),(11,19),(11,23),(11,29),(11,31),(11,37),(11,41),(11,43),(11,47),(11,53),(11,59),(11,61),(13,23),(17,23),(17,47),(19,23),(23,29),(23,37),(23,41),(23,43),(23,47),(23,53),(23,59),(23,61),(29,47),(31,41),(31,47),(37,47),(41,47),(47,53),(47,59)]

/-- A sufficient condition for the original equation at any size. -/
def Test (n : ℕ) :=
  (∃ p ∈ primes, ∃ q ∈ primes, ∃ r ∈ primes,
    p<q ∧ q<r ∧ root n p ∧ root n q ∧ root n r) ∨
  (∃ p q, (p,q) ∈ goodPairs ∧ root n p ∧ root n q) ∨
  (3 ∣ 20*n+2 ∧ ((∃ p ∈ [11,13,17,19,23,29,37,41,47,61,73,109,127], root n p) ∨
    (root n 31 ∧ root n 59) ∨ (root n 43 ∧ root n 53))) ∨
  (7 ∣ 20*n+2 ∧ ((∃ p ∈ [11,17,23,29,31,37,43,53,73], root n p) ∨
    (∃ p ∈ [13,19,41,47,59,61], ∃ q ∈ [13,19,41,47,59,61], p<q ∧ root n p ∧ root n q)))

theorem via_primes {n : ℕ} (ne : n≠1) (test : Test n) : IsRepresentable n := by
  by_cases le : n≤1000000000
  · exact (billion n le).mpr ne
  by_cases sf : Squarefree (20*n+2)
  · by_contra no
    let m := 20*n+2
    have gap : ¬ ∃ k y z : ℤ, 25*k^2+y^2+z^2=(m:ℤ) := by
      rintro ⟨k,y,z,e⟩
      unfold m at e
      push_cast at e
      exact no (rep_of_form n k y z e)
    have h20 : m%20=2 := by unfold m;omega
    have big : 20000000002 < m := by unfold m;omega
    have s := from_exception m big h20 sf gap
    rcases test with ⟨p,a,q,b,r,c,i,j,x,y,z⟩|⟨p,q,e,x,y⟩|⟨t,e⟩|⟨u,e⟩
    · exact upper.three (m:=m) s a b c i j x y z
    · exact exceptions.special (m:=m) s e x y
    · rcases e with ⟨p,h,x⟩|⟨x,y⟩|⟨x,y⟩
      · exact ram3.one (m:=m) s (Or.inr ⟨by decide,t⟩) h x
      · exact mixed3 (31,59,3) (by decide) (m:=m) s
          (Or.inl x) (Or.inl y) (Or.inr ⟨by decide,t⟩)
      exact mixed3 (43,53,3) (by decide) (m:=m) s
        (Or.inl x) (Or.inl y) (Or.inr ⟨by decide,t⟩)
    rcases e with ⟨p,h,x⟩|⟨p,h,q,d,i,x,y⟩
    · exact ram7.one (m:=m) s (Or.inr ⟨by decide,u⟩) h x
    exact pair7.two (m:=m) s (Or.inr ⟨by decide,u⟩) h d i x y
  exact nonsquarefree _ sf

/-- An infinite arithmetic progression covered by the three-prime test. -/
theorem progression (t : ℕ) : IsRepresentable (13*17*19*t+238) := by
  apply via_primes (by omega)
  refine Or.inl ⟨13,by decide,17,by decide,19,by decide,by decide,by decide,?_,?_,?_⟩
  · refine ⟨3,by decide,?_⟩
    push_cast
    rw [show (4199:ZMod 13)=0 by decide]
    simp only [zero_mul,zero_add]
    decide
  · refine ⟨7,by decide,?_⟩
    push_cast
    rw [show (4199:ZMod 17)=0 by decide]
    simp only [zero_mul,zero_add]
    decide
  · refine ⟨8,by decide,?_⟩
    push_cast
    rw [show (4199:ZMod 19)=0 by decide]
    simp only [zero_mul,zero_add]
    decide

end FiveWays
