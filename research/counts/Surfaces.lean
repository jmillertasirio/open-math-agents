import Pairing

/-! Combining the fourth-coordinate counts by the Chinese remainder theorem. -/

namespace Peaks
open SunRatio Finset

section Ring
variable {R S : Type*} [CommRing R] [CommRing S] (d : ℤ)

def onSurface (e : R →+* S) (v : Surface R d) : Surface S d :=
  ⟨(e v.val.1,mapTriple e v.val.2),by
    change (e v.val.1)^2+3*poly (mapTriple e v.val.2)-1=_
    rw [←map_poly]
    simpa only [map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,map_intCast] using congrArg e v.property⟩

def surfaceEquiv (e : R ≃+* S) : Surface R d ≃ Surface S d where
  toFun := onSurface d e.toRingHom
  invFun := onSurface d e.symm.toRingHom
  left_inv := by rintro ⟨⟨a,x,y,z⟩,h⟩;apply Subtype.ext;simp [onSurface,mapTriple]
  right_inv := by rintro ⟨⟨a,x,y,z⟩,h⟩;apply Subtype.ext;simp [onSurface,mapTriple]

def bothSurfaces (R S : Type*) [CommRing R] [CommRing S] :
    Surface (R × S) d ≃ Surface R d × Surface S d where
  toFun v := (onSurface d (RingHom.fst R S) v,onSurface d (RingHom.snd R S) v)
  invFun v :=
    ⟨((v.1.val.1,v.2.val.1),(v.1.val.2.1,v.2.val.2.1),
      (v.1.val.2.2.1,v.2.val.2.2.1),(v.1.val.2.2.2,v.2.val.2.2.2)),
      Prod.ext v.1.property v.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Ring

theorem surface_mul {m n : ℕ} (e : m.Coprime n) (d : ℤ) :
    Nat.card (Surface (ZMod (m*n)) d) =
      Nat.card (Surface (ZMod m) d) * Nat.card (Surface (ZMod n) d) := by
  rw [Nat.card_congr ((surfaceEquiv d (ZMod.chineseRemainder e)).trans
    (bothSurfaces d _ _)),Nat.card_prod]

theorem surface_prod (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime) (d : ℤ) :
    Nat.card (Surface (ZMod (∏ p ∈ S, p)) d) =
      ∏ p ∈ S, Nat.card (Surface (ZMod p) d) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact @Nat.card_unique (Surface (ZMod 1) d) ⟨⟨(0,0,0,0),Subsingleton.elim _ _⟩⟩ inferInstance
  | @insert p S hS ih =>
    have hp := h p (mem_insert_self ..)
    have old : ∀ a ∈ S, a.Prime := fun a f => h a (mem_insert_of_mem f)
    have cop : p.Coprime (∏ a ∈ S, a) := by
      apply Nat.Coprime.prod_right
      intro a ha
      exact (Nat.coprime_primes hp (old a ha)).mpr (fun e => hS (e ▸ ha))
    rw [prod_insert hS,prod_insert hS,surface_mul cop,ih old]

theorem low {M : ℕ} (S : Finset ℕ) (d : ℤ) (hd : d≠0) (hm : M=∏ p ∈ S, p)
    (h : ∀ p ∈ S, p.Prime ∧ 5≤p ∧ d.natAbs<p) :
    Nat.card (Surface (ZMod M) d) ≤ M^3 := by
  rw [hm,surface_prod S (fun p hp => (h p hp).1),←prod_pow]
  refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
  intro p hp
  obtain ⟨pr,h5,small⟩ := h p hp
  have e : ¬(p:ℤ)∣d := by
    intro k
    have g : p∣d.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr k
    exact not_le.mpr small (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) g)
  rw [prime_surface _ pr h5,if_neg e,add_zero,pow_succ,pow_two]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem many_factors (S : Finset ℕ) :
    1+(∑ p ∈ S, (1:ℝ)/p)/2 ≤ ∏ p ∈ S, (1+1/(p:ℝ)/2) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    rw [sum_insert h,prod_insert h]
    have u := mul_le_mul_of_nonneg_left ih (show 0≤1+1/(p:ℝ)/2 by positivity)
    have g : 0≤∑ j ∈ S, (1:ℝ)/j := sum_nonneg (by intros; positivity)
    nlinarith [mul_nonneg (show 0≤1/(p:ℝ) by positivity) g]

theorem rich {M L : ℕ} (S : Finset ℕ) (hm : M=∏ p ∈ S, p)
    (h : ∀ p ∈ S, p.Prime ∧ 5≤p)
    (density : (2:ℝ)*L<∑ p ∈ S, (1:ℝ)/p) :
    L*M^3 < Nat.card (Surface (ZMod M) 0) := by
  have pm : 0<M := by rw [hm]; exact prod_pos fun p hp => (h p hp).1.pos
  have pm' : 0<(M:ℝ) := by exact_mod_cast pm
  have a : (L:ℝ)< ∏ p ∈ S, (1+1/(p:ℝ)/2) := by linarith [many_factors S]
  have b : (L:ℝ)*(M:ℝ)^3 < (Nat.card (Surface (ZMod M) 0):ℝ) := by
    apply (mul_lt_mul_of_pos_right a (pow_pos pm' 3)).trans_le
    rw [hm,surface_prod _ (fun p hp => (h p hp).1)]
    push_cast
    rw [←prod_pow,←prod_mul_distrib]
    apply prod_le_prod (fun _ _ => by positivity)
    intro p hp
    obtain ⟨pr,h5⟩ := h p hp
    have pos : 0<(p:ℝ) := by exact_mod_cast pr.pos
    have l : (5:ℝ)≤p := by exact_mod_cast h5
    rw [prime_surface p pr h5,if_pos (dvd_zero _)]
    have pp : 1≤p*p := Nat.mul_pos pr.pos pr.pos
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub pp]
    push_cast
    have z : 1/(p:ℝ)/2 * (p:ℝ)^3 = (p:ℝ)^2/2 := by field_simp
    rw [add_mul,z]
    nlinarith
  exact_mod_cast b

theorem select_modulus (Q J L : ℕ) (hQ : 0<Q) :
    ∃ M, 0<M ∧ Q.Coprime M ∧ Nat.Coprime M 12 ∧
      L*M^3<Nat.card (Surface (ZMod M) 0) ∧
      ∀ j : ℤ, j≠0 → j.natAbs≤J → Nat.card (Surface (ZMod M) (12*j))≤M^3 := by
  obtain ⟨S,hS,f⟩ := primes_above (Q+12*J+12) (2*L)
  let M := ∏ p ∈ S, p
  have g : ∀ p ∈ S, p.Prime ∧ 5≤p := fun p h => ⟨(hS p h).1,(hS p h).2.1⟩
  have away (a : ℕ) (ha : 0<a) (l : a≤Q+12*J+12) : a.Coprime M := by
    apply Nat.Coprime.prod_right
    intro p hp
    rw [Nat.coprime_comm,(g p hp).1.coprime_iff_not_dvd]
    exact fun k => not_le.mpr (hS p hp).2.2 ((Nat.le_of_dvd ha k).trans l)
  push_cast at f
  refine ⟨M,prod_pos (fun p hp => (g p hp).1.pos),away Q hQ (by omega),
    (away 12 (by decide) (by omega)).symm,rich S rfl g f,?_⟩
  intro j j0 h
  apply low S _ (mul_ne_zero (by decide) j0) rfl
  intro p hp
  refine ⟨(g p hp).1,(g p hp).2,?_⟩
  rw [Int.natAbs_mul,show (12:ℤ).natAbs=12 by rfl]
  have := (hS p hp).2.2
  omega

end Peaks
