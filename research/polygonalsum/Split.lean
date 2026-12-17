import FactorLayers
import FactorRoots

/-!
# A polynomial bound when two residue classes are available

If a class cannot be represented, its lifted offset has a small stable
remainder. Two failing classes would give the same remainder modulo a
smooth number at least K. They would therefore agree also modulo c.
-/
namespace PentagonalTail
namespace Factor
open OMA.S_oeis_a373421

/-- Choose enough layers to absorb c in the comparison of two remainders. -/
theorem layers_for {K c : ℕ} (hc : 0 < c) (hk : 2^202*c*c ≤ K) :
    ∃ B, 67 ≤ B ∧ c*(2^194*3^(B-63)) ≤ K ∧ c*3^67 ≤ 3^B := by
  let j := Nat.log 3 c + 1
  have hlo : c < 3^j := Nat.lt_pow_succ_log_self (by decide) _
  have hhi : 3^j ≤ 3*c := by
    unfold j
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hc.ne')
  refine ⟨67+j,by omega,?_,?_⟩
  · rw [show 67+j-63 = 4+j by omega,pow_add]
    calc
      _ ≤ c*(2^194*(3^4*(3*c))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ hhi))
      _ = (2^194*3^5)*c*c := by ring
      _ ≤ 2^202*c*c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ ≤ K := hk
  · rw [pow_add,Nat.mul_comm c]
    exact Nat.mul_le_mul_left _ hlo.le

abbrev SmoothMatch (K X Y : ℕ) := X ≡ Y [MOD 2*(2^(4*K)*3^(4*K))]

theorem Small.compare {X Y K c d e b : ℕ} (hc : 0 < c) (he : SmoothMatch K X Y)
    (hx : Small X K c b d) (hy : Small Y K c b e) :
    ∃ a, K ≤ c*(2^a*3^b) ∧ d ≡ e [MOD 2^a*3^b] := by
  obtain ⟨_,r,hr,hr',hd⟩ := hx
  obtain ⟨_,s,hs,hs',hf⟩ := hy
  let a := min r s
  have ha : K ≤ c*(2^a*3^b) := by
    rcases le_total r s with h | h
    · simpa only [a,min_eq_left h] using hr
    · simpa only [a,min_eq_right h] using hs
  have hv : 2^a*3^b ∣ c*(2^r*3^b) :=
    dvd_mul_of_dvd_right (Nat.mul_dvd_mul_right (pow_dvd_pow 2 (min_le_left _ _)) _) _
  have hw : 2^a*3^b ∣ c*(2^s*3^b) :=
    dvd_mul_of_dvd_right (Nat.mul_dvd_mul_right (pow_dvd_pow 2 (min_le_right _ _)) _) _
  have hsz := (Nat.le_of_dvd (by positivity) hv).trans hr'
  have h := he.of_dvd (dvd_mul_of_dvd_right (smooth_dvd hsz) 2)
  refine ⟨a,ha,?_⟩
  rw [← hd,← hf]
  exact ((Nat.mod_modEq _ _).of_dvd hv).trans (h.trans ((Nat.mod_modEq _ _).of_dvd hw).symm)

theorem Small.index {X K c b d : ℕ} (h : Small X K c b d) : X ≡ d [MOD c] := by
  obtain ⟨_,a,_,_,he⟩ := h
  rw [← he]
  exact ((Nat.mod_modEq _ _).of_dvd (dvd_mul_right _ _)).symm

theorem same_root {n K X Y c : ℕ} (hb : Boundary n K) (hc : 0 < c)
    (hk : 2^202*c*c ≤ K) (hx : Roots n K c X) (hy : Roots n K c Y)
    (he : SmoothMatch K X Y) (badX : ¬Realizes n c (K+X)) (badY : ¬Realizes n c (K+Y)) :
    X ≡ Y [MOD c] := by
  obtain ⟨B,hB,hlo,hhi⟩ := layers_for hc hk
  have hs : Supported K c := supported hc <|
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 1330 ≤ 2^202))).trans hk
  obtain ⟨d,hd⟩ := stable hb hc hs hx badX hB hlo
  obtain ⟨e,hf⟩ := stable hb hc hs hy badY hB hlo
  have dx := hd 67 le_rfl hB
  have ey := hf 67 le_rfl hB
  obtain ⟨a,ha,hh⟩ := Small.compare hc he dx ey
  obtain ⟨_,_,hg⟩ := Small.compare hc he (hd B hB le_rfl) (hf B hB le_rfl)
  have hde : d ≡ e [MOD 2^a*3^B] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow _ _ (by decide))).mp
      ⟨hh.of_dvd (dvd_mul_right _ _),hg.of_dvd (dvd_mul_left _ _)⟩
  have hv : K ≤ 2^a*3^B := by
    rw [Nat.mul_left_comm] at ha
    exact ha.trans (Nat.mul_le_mul_left _ hhi)
  have hdf := dx.1
  have heg := ey.1
  have h := hde.eq_of_lt_of_lt (by omega) (by omega)
  rw [h] at dx
  exact dx.index.trans ey.index.symm

/-- At most one congruence class of indices solving P(r) ≡ n can fail. -/
theorem two_roots {n K c r s : ℕ} (hb : Boundary n K) (hc : 0 < c) (ho : Odd c)
    (hk : 2^202*c*c ≤ K) (hr : polygonal r ≡ n [MOD c]) (hs : polygonal s ≡ n [MOD c])
    (hne : ¬r ≡ s [MOD c]) : Realizes n c r ∨ Realizes n c s := by
  have hl : c ≤ K :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^202*c)).trans hk
  obtain ⟨Z,_,hz,_⟩ := supplies n K
  obtain ⟨X,hx,hxr,hxz⟩ := lift_odd hc ho hl hr hz
  obtain ⟨Y,hy,hys,hyz⟩ := lift_odd hc ho hl hs hz
  by_contra! h
  have he := same_root hb hc hk hx hy (hxz.trans hyz.symm)
    (fun p => h.1 (p.transfer hxr)) (fun p => h.2 (p.transfer hys))
  exact hne (hxr.symm.trans ((he.add_left K).trans hys))

theorem split {n K c r : ℕ} (hb : Boundary n K) (hc : 0 < c) (ht : c.Coprime 6)
    (hk : 2^202*c*c ≤ K) (hr : polygonal r ≡ n [MOD c]) (hs : ¬6*r ≡ 1 [MOD c]) :
    Represents n c := by
  obtain ⟨s,h,hne⟩ := conjugate hc ht hr hs
  have ho : Odd c := Nat.coprime_two_left.mp (ht.of_dvd_right (by decide : 2 ∣ (6:ℕ))).symm
  exact (two_roots hb hc ho hk hr h hne).elim Realizes.forget Realizes.forget

end Factor
end PentagonalTail
