import Local

/-!
# Local counts for a weighted comparison between shifts

Attach a fourth coordinate a with a² = −(12n+2). A representation
of n+j then determines a point of a four-dimensional quadratic
surface at level 12j. Over the primes used below the surface has
p³+p²−p points at level zero and p³−p at every other level.
-/
namespace Peaks

open SunRatio Finset

abbrev Quad (R : Type*) := R × Triple R
abbrev Surface (R : Type*) [CommRing R] (d : ℤ) :=
  {v : Quad R // v.1^2+3*poly v.2-1=(d:R)}

def pairing {R : Type*} [CommRing R] (v w : R × R) := v.1*w.1+v.2*w.2

abbrev Pairs (K : Type*) [CommRing K] (d : K) :=
  {t : (K × K) × (K × K) // pairing t.1 t.2=d}

section Field
variable {K : Type*} [Field K]

def flatten (h : (2:K)≠0) : Quad K ≃ (K × K) × (K × K) where
  toFun t := ((t.1-t.2.1,t.2.2.1),(t.1+t.2.1,t.2.2.2))
  invFun t := ((t.2.1+t.1.1)/2,(t.2.1-t.1.1)/2,t.1.2,t.2.2)
  left_inv := by
    rintro ⟨x,y,z,w⟩
    simp only [Prod.mk.injEq,and_true]
    constructor <;> field_simp <;> ring
  right_inv := by
    rintro ⟨⟨x,y⟩,z,w⟩
    simp only [Prod.mk.injEq,and_true]
    constructor <;> field_simp <;> ring

theorem split_surface (h2 : (2:K)≠0) (h6 : (6:K)≠0) (h12 : (12:K)≠0)
    {r s : K} (e : r^2+s^2= -1) (d : ℤ) :
    Nat.card (Surface K d) = Nat.card (Pairs K (d:K)) := by
  let L := (affineEquiv h6 h12).trans (splitEquiv r s e h2)
  let A := (Equiv.prodCongr (Equiv.refl K) L).trans (flatten h2)
  apply Nat.card_congr
  refine A.subtypeEquiv ?_
  rintro ⟨a,t⟩
  let u := splitMap r s (affine t)
  change a^2+3*poly t-1=(d:K) ↔ (a-u.1)*(a+u.1)+u.2.1*u.2.2=(d:K)
  have w : u.2.1*u.2.2-u.1^2=3*poly t-1 := (split_norm r s e _).trans (affine_norm t)
  rw [show (a-u.1)*(a+u.1)+u.2.1*u.2.2=a^2+3*poly t-1 by linear_combination w]

theorem row_card {u : K × K} (hu : u≠0) (d : K) :
    Nat.card {v : K × K // pairing u v=d} = Nat.card K := by
  by_cases h : u.1=0
  · have g : u.2≠0 := fun e => hu (Prod.ext h e)
    apply Nat.card_congr
    refine ⟨fun v => v.val.1,fun t => ⟨(t,d/u.2),?_⟩,?_,fun _ => rfl⟩
    · simp [pairing,h,mul_div_cancel₀ _ g]
    rintro ⟨⟨x,y⟩,hy⟩
    simp only [pairing,h,zero_mul,zero_add] at hy
    apply Subtype.ext
    exact Prod.ext rfl ((div_eq_iff g).mpr (by rw [mul_comm,hy]))
  apply Nat.card_congr
  refine ⟨fun v => v.val.2,fun t => ⟨((d-u.2*t)/u.1,t),?_⟩,?_,fun _ => rfl⟩
  · simp [pairing,mul_div_cancel₀ _ h]
  rintro ⟨⟨x,y⟩,hy⟩
  simp only [pairing] at hy
  apply Subtype.ext
  exact Prod.ext ((div_eq_iff h).mpr (by linear_combination -hy)) rfl

theorem pairs_card [Fintype K] [DecidableEq K] (d : K) :
    Nat.card (Pairs K d) =
    (Nat.card K * Nat.card K-1)*Nat.card K + if d=0 then Nat.card K * Nat.card K else 0 := by
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun v w : K × K => pairing v w=d)),
    Nat.card_sigma,←sum_erase_add _ _ (mem_univ (0:K × K))]
  congr 1
  · calc
      _ = ∑ _u ∈ (univ : Finset (K × K)).erase 0, Nat.card K :=
        sum_congr rfl (fun i h => row_card (mem_erase.mp h).1 d)
      _ = _ := by simp [Nat.card_eq_fintype_card,card_erase_of_mem]
  by_cases h : d=0
  · subst d
    simp [pairing]
  simp [pairing,Ne.symm h,h]

end Field

theorem prime_surface (p : ℕ) (hp : p.Prime) (h5 : 5≤p) (d : ℤ) :
    Nat.card (Surface (ZMod p) d) =
    (p*p-1)*p + if (p:ℤ) ∣ d then p*p else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have small (j : ℕ) (hj : 0<j) (hl : j<p) : (j:ZMod p)≠0 :=
    fun h => Nat.not_dvd_of_pos_of_lt hj hl ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have h2 : (2:ZMod p)≠0 := small 2 (by decide) (by omega)
  have h3 : (3:ZMod p)≠0 := small 3 (by decide) (by omega)
  have h6 : (6:ZMod p)≠0 := by rw [show (6:ZMod p)=2*3 by ring]; exact mul_ne_zero h2 h3
  have h12 : (12:ZMod p)≠0 := by rw [show (12:ZMod p)=2*6 by ring]; exact mul_ne_zero h2 h6
  obtain ⟨r,s,e⟩ := ZMod.sq_add_sq p (-1)
  rw [split_surface h2 h6 h12 e,pairs_card,Nat.card_zmod]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]

end Peaks
