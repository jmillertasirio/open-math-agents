import FactorHit
import FactorRoots

/-!
# An effective local criterion for every odd modulus

For sufficiently large n relative to c, every index class giving n
modulo c occurs in a representation with a practical multiple of 162c.
The modulus need not be squarefree or prime to three.
-/
namespace PentagonalTail
namespace Factor
open OMA.S_oeis_a373421

theorem prescribed {n K c r : ℕ} (hb : Boundary n K) (hc : 0 < c) (ho : Odd c)
    (hsz : Supported K c) (hk : 665*gapThreshold*c ≤ K) (hr : polygonal r ≡ n [MOD c]) :
    Realizes n c r := by
  have hl : c ≤ K := (Nat.le_mul_of_pos_left _ (by decide +kernel :
    0 < 665*gapThreshold)).trans hk
  obtain ⟨B,hB,hlo,hhi⟩ := last hc hk
  obtain ⟨Z,W,hz,hw,he,hne⟩ := supplies n K
  obtain ⟨X,hx,hxr,hxz⟩ := lift_odd hc ho hl hr hz
  obtain ⟨Y,hy,hyr,hyw⟩ := lift_odd hc ho hl hr hw
  have hd₃ : 3^(4*K) ∣ 2*(2^(4*K)*3^(4*K)) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hd₂ : 2 ∣ 2*(2^(4*K)*3^(4*K)) := dvd_mul_right _ _
  have h₃ := (hxz.of_dvd hd₃).trans (he.trans (hyw.of_dvd hd₃).symm)
  have h₂ : X%2 ≠ Y%2 := fun h => hne
    ((hxz.of_dvd hd₂).symm.trans ((show X ≡ Y [MOD 2] from h).trans (hyw.of_dvd hd₂)))
  have hs : 3^B ≤ K := (Nat.le_mul_of_pos_left _ hc).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2^200)).trans hlo)
  have hr' := Nat.ModEq.add_left_cancel' _ (hxr.trans hyr.symm)
  have hxy := joint hc hl hB hs hr' h₃
  rcases of_pair hb hc hsz hk hx hy hB hlo hhi hxy h₂ with h | h
  · exact h.transfer hxr
  · exact h.transfer hyr

theorem large_K {n K N : ℕ} (hb : Boundary n K) (h : 3*N^2 < 2*n) : N ≤ K := by
  have hn := hb.2.1
  have ht := twice_add K
  by_contra! hh
  have hm := Nat.pow_le_pow_left hh.le 2
  nlinarith only [hn,ht,h,hm,Nat.zero_le K]

theorem scale_square {n K c D E : ℕ} (hb : Boundary n K) (hc : 0 < c)
    (h : 3*D^2 < 2*E) (hl : E*c^2 ≤ n) : D*c ≤ K := by
  apply large_K hb
  calc
    _ = (3*D^2)*c^2 := by ring
    _ < 2*E*c^2 := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = 2*(E*c^2) := by ring
    _ ≤ 2*n := Nat.mul_le_mul_left _ hl

/-- The linear-in-c and quadratic-in-c bounds on K are kept separate. -/
theorem uniform {n c r : ℕ} (hc : 0 < c) (ho : Odd c) (hr : polygonal r ≡ n [MOD c])
    (hl : 10^10636*c^2 ≤ n) (hq : 3000000*c^4 ≤ n) : Realizes n c r := by
  obtain ⟨K,hb⟩ := boundary_exists n (lt_of_lt_of_le (by positivity) hq)
  have h₁ : 3*(665*gapThreshold)^2 < 2*10^10636 := by decide +kernel
  have h₂ : 665*gapThreshold*c ≤ K := scale_square hb hc h₁ hl
  have h₃ : 1330*c*c ≤ K := by
    apply large_K hb
    calc
      3*(1330*c*c)^2 = 5306700*c^4 := by ring
      _ < 6000000*c^4 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 2*(3000000*c^4) := by ring
      _ ≤ 2*n := Nat.mul_le_mul_left _ hq
  exact prescribed hb hc ho (supported hc h₃) h₂ hr

theorem necessary {n c : ℕ} (h : Represents n c) :
    ∃ r, polygonal r ≡ n [MOD c] := by
  obtain ⟨m,k,_,hd,rfl⟩ := h
  exact ⟨k,by simpa using ((Nat.modEq_zero_iff_dvd.mpr hd).add_right (polygonal k)).symm⟩

/-- An exact local condition, also forcing 162c in the positive direction. -/
theorem criterion {n c : ℕ} (hc : 0 < c) (ho : Odd c)
    (hl : 10^10636*c^2 ≤ n) (hq : 3000000*c^4 ≤ n) :
    Represents n c ↔ ∃ r, polygonal r ≡ n [MOD c] := by
  refine ⟨necessary,?_⟩
  rintro ⟨r,hr⟩
  exact (uniform hc ho hr hl hq).forget

end Factor
end PentagonalTail
