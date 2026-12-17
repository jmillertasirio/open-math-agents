import Split
import Rich
import Separate

/-!
# One lifted root suffices at large size

If P(K+d) exceeds n, twice the excess is a positive multiple of the
product of two endpoint powers and c. This forces a lower bound for d
without using the parity of a second root. The zero excess case is
treated by the construction in Rich.lean.
-/
namespace PentagonalTail
namespace Factor
open OMA.S_oeis_a373421

theorem endpoint {n K X c b d E : ℕ} (hx : Roots n K c X)
    (hs : Small X K c b d) (he : 2*polygonal (K+d) = 2*n+E) :
    ∃ a, K ≤ c*(2^a*3^b) ∧ c*(2^a*3^b) ∣ E := by
  obtain ⟨_,a,hlo,hhi,hd⟩ := hs
  have h : d ≡ X [MOD c*(2^a*3^b)] := by rw [← hd]; exact Nat.mod_modEq _ _
  have hm := (twice_congr (Or.inl (h.add_left K))).trans ((hx a b hhi).mul_left 2)
  rw [he] at hm
  refine ⟨a,hlo,Nat.modEq_zero_iff_dvd.mp ?_⟩
  exact Nat.ModEq.add_left_cancel' (2*n) (by rw [Nat.add_zero]; exact hm)

theorem large_divisor {c E a b f g : ℕ} (hc : 0 < c)
    (hu : c*(2^a*3^f) ∣ E) (hv : c*(2^g*3^b) ∣ E) :
    c*(2^a*3^b) ∣ E := by
  have h₁ := (Nat.mul_dvd_mul_left c (dvd_mul_right (2^a) (3^f))).trans hu
  have h₂ := (Nat.mul_dvd_mul_left c (dvd_mul_left (3^b) (2^g))).trans hv
  obtain ⟨u,rfl⟩ := (dvd_mul_right c (2^a)).trans h₁
  exact Nat.mul_dvd_mul_left _ ((Nat.Coprime.pow a b (by decide : Nat.Coprime 2 3)).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mul_dvd_mul_left hc h₁) (Nat.dvd_of_mul_dvd_mul_left hc h₂))

theorem excess {n K d : ℕ} (hb : Boundary n K) (hd : 2*d < K) :
    2*polygonal (K+d) ≤ 2*n+9*K*(d+1) := by
  have ht := hb.2.2 (K-1) (by omega)
  have he : K-1+1=K := by omega
  have h₁ := twice_add (K+d)
  have h₂ := twice_add (K-1)
  have h₃ := Nat.mul_le_mul_right (d+1) (show d ≤ K by omega)
  nlinarith only [h₁,h₂,h₃,ht,he,congrArg (fun j : ℕ => j*j) he,Nat.zero_le K,Nat.zero_le d]

def loss (c : ℕ) := 18*ratioBound*3^67*c

theorem loss_large {c : ℕ} (hc : 0 < c) : 1330 ≤ loss c := by
  have h : 1330 ≤ 18*ratioBound*3^67 := by decide +kernel
  exact h.trans (Nat.le_mul_of_pos_right _ hc)

theorem absorb {K L d : ℕ} (hl : 2*L ≤ K) (hh : K ≤ L*(d+1)) :
    K ≤ 2*L*d := by
  rw [Nat.mul_add,Nat.mul_one] at hh
  rw [Nat.mul_assoc]
  omega

theorem separated_one {n K X c d B : ℕ} (hb : Boundary n K)
    (hc : 0 < c) (hk : 2^210*c*c ≤ K) (hl : loss c ≤ K)
    (hu : K < ratioBound*(c*3^B)) (hx : Roots n K c X)
    (bad : ¬Realizes n c (K+X)) (h₁ : Small X K c 67 d)
    (h₂ : Small X K c B d) : K ≤ loss c*d := by
  have hne : n < polygonal (K+d) := by
    by_contra! h
    have hn := hb.2.1
    have hm := pentagonal_monotone (show K ≤ K+d by omega)
    have hd : d=0 := by
      have hu' := twice_add (K+d)
      have hv := twice_add K
      have hj : d ≤ d*d := Nat.le_mul_self _
      nlinarith only [h,hn,hm,hu',hv,hj,Nat.zero_le (K*d)]
    have hxr := h₁.index
    rw [hd,Nat.add_zero] at h
    rw [hd] at hxr
    have hkr : K+X ≡ K [MOD c] := by simpa only [Nat.add_zero] using hxr.add_left K
    apply bad
    rw [le_antisymm hn h]
    exact (exact_index hc hk).transfer hkr.symm
  let E := 2*polygonal (K+d)-2*n
  have he : 2*polygonal (K+d) = 2*n+E := by unfold E; omega
  have he' : 0 < E := by omega
  obtain ⟨a,ha,ha'⟩ := endpoint hx h₁ he
  obtain ⟨g,_,hg'⟩ := endpoint hx h₂ he
  have hlow := Nat.le_of_dvd he' (large_divisor hc ha' hg')
  have hhigh : E ≤ 9*K*(d+1) := by have := excess hb h₁.1; omega
  let L := 9*ratioBound*3^67*c
  have hv : K*K ≤ K*(L*(d+1)) := by
    calc
      _ ≤ c*(2^a*3^67)*(ratioBound*(c*3^B)) := Nat.mul_le_mul ha hu.le
      _ = (c*(2^a*3^B))*(ratioBound*3^67*c) := by ring
      _ ≤ (9*K*(d+1))*(ratioBound*3^67*c) :=
        Nat.mul_le_mul_right _ (hlow.trans hhigh)
      _ = _ := by unfold L; ring
  have hsmall := Nat.le_of_mul_le_mul_left hv hb.1
  rw [show loss c = 2*L by unfold loss L; ring] at hl ⊢
  exact absorb hl hsmall

end Factor
end PentagonalTail
