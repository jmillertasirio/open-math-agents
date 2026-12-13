import Earlier
import Signed
import Reduction

/-!
# Local conditions for representation counts

The imported proofs give ThreeSquares.cor24z and the finite field count
and prime sum in SunRatio. Here we keep the dense modulus coprime to any
prescribed positive Q. This lets us impose another progression unchanged.
-/

namespace Peaks

open SunRatio Finset

theorem signed (b : ℕ) : ∃ r : Triple ℤ, poly r=4*(b:ℤ)+1 := by
  obtain ⟨u,v,w,h,_,hu⟩ := ThreeSquares.cor24z b
  have g := ThreeSquares.sq2 u
  have j := ThreeSquares.sq2 v
  obtain ⟨y,hy⟩ : ∃ y : ℤ, (6*y-1)^2 = u^2 := by
    rcases hu with hu|hu
    · refine ⟨(1-u)/6,?_⟩
      rw [show 6*((1-u)/6)-1= -u by omega,neg_sq]
    exact ⟨(u+1)/6,by rw [show 6*((u+1)/6)-1=u by omega]⟩
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (4*z-1)^2=v^2 := by
    rcases (show v%4=1 ∨ v%4=3 from by omega) with ht|ht
    · refine ⟨(1-v)/4,?_⟩
      rw [show 4*((1-v)/4)-1= -v by omega,neg_sq]
    exact ⟨(v+1)/4,by rw [show 4*((v+1)/4)-1=v by omega]⟩
  refine ⟨(w,y,z),?_⟩
  rw [←hy,←hz] at h
  dsimp [poly]
  linarith

theorem seed (b q : ℕ) : ∃ r : Triple (ZMod (4*q)), poly r=↑(4*b+1 : ℕ) := by
  obtain ⟨r,hr⟩ := signed b
  refine ⟨mapTriple (Int.castRingHom _) r,?_⟩
  rw [←map_poly,hr]
  simp

theorem primes_above (Q L : ℕ) : ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 5≤p ∧ Q<p) ∧
    (L:ℝ) < ∑ p ∈ S, 1/(p:ℝ) := by
  obtain ⟨A,hA,h⟩ := prime_sum (2*(L+Q+2))
  let S := A.filter (fun p => Q<p)
  let T := A.filter (fun p => ¬Q<p)
  have t : T.card ≤ Q+1 := by
    apply le_trans _ (card_range (Q+1)).le
    apply card_le_card
    intro p hp
    have := (mem_filter.mp hp).2
    exact mem_range.mpr (by omega)
  have l : (∑ p ∈ T, 1/(p:ℝ)) ≤ T.card := by
    have w : (∑ p ∈ T, 1/(p:ℝ)) ≤ T.card • (1:ℝ) := by
      apply sum_le_card_nsmul
      intro p hp
      have g := (hA p (mem_filter.mp hp).1).2
      exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (by exact_mod_cast (show 1≤p by omega))
        |>.trans (by norm_num)
    simpa using w
  refine ⟨S,fun p hp => ?_,?_⟩
  · obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact ⟨(hA p h1).1,(hA p h1).2,h2⟩
  have r : (∑ p ∈ S, 1/(p:ℝ)) + (∑ p ∈ T, 1/(p:ℝ)) = ∑ p ∈ A, 1/(p:ℝ) :=
    sum_filter_add_sum_filter_not _ _ _
  have t' : (T.card:ℝ)≤Q+1 := by exact_mod_cast t
  push_cast at h
  linarith

/-- The multiplicity of the zero fibre can be increased while avoiding Q.
The product calculation follows SunRatio.dense_modulus in the earlier proof. -/
theorem dense_away (Q L : ℕ) (hQ : 0<Q) : ∃ M : ℕ, 0 < M ∧ Q.Coprime M ∧
    L*M^2 < Nat.card (Zeros (ZMod M)) := by
  obtain ⟨S,hs,hb⟩ := primes_above Q L
  let M := ∏ p ∈ S, p
  have hm : 0 < M := prod_pos fun p h => (hs p h).1.pos
  have cop : Q.Coprime M := by
    apply Nat.Coprime.prod_right
    intro p hp
    rw [Nat.coprime_comm,(hs p hp).1.coprime_iff_not_dvd]
    exact fun d => not_le.mpr (hs p hp).2.2 (Nat.le_of_dvd hQ d)
  have hfactor : (Nat.card (Zeros (ZMod M)) : ℝ) =
      (M:ℝ)^2 * ∏ p ∈ S, (1+1/(p:ℝ)) := by
    dsimp [M]
    rw [squarefree_count S (fun p h => ⟨(hs p h).1,(hs p h).2.1⟩)]
    push_cast
    rw [← prod_pow, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hn : (p:ℝ) ≠ 0 := by exact_mod_cast (hs p hp).1.ne_zero
    field_simp
  have hP : (L:ℝ) < ∏ p ∈ S, (1+1/(p:ℝ)) := by linarith [prod_lower S]
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  have hlt : (L:ℝ) * (M:ℝ)^2 < (Nat.card (Zeros (ZMod M)) : ℝ) := by
    rw [hfactor, mul_comm (L:ℝ)]
    exact mul_lt_mul_of_pos_left hP (sq_pos_of_pos hm')
  exact ⟨M,hm,cop,by exact_mod_cast hlt⟩

end Peaks
