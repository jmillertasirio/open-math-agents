import SplitProof
import OMAStatements.S_oeis_a254661

/-!
# The companion pentagonal sign

A160325 uses k(3k−1)/2. The count in A254661 uses k(3k+1)/2.
The same representation and reflection lemmas give positivity in both
problems for non-squarefree 6n+1 or for either of the two split tests.
-/

namespace OMA.R_oeis_a160325_R1_H2_R1.Pentagon

theorem major {n : ℕ} {x y z : ℤ}
    (h : x^2+3*y^2+24*z^2=6*(n:ℤ)+1) (hx : x%3=1) (hp : 0<x+3*y) :
    ∃ t j k : ℕ, t*(t+1)/2+(2*j)^2+k*(3*k+1)/2=n := by
  obtain ⟨hv,t,j,he⟩ := toOdd h
  let k : ℕ := ((x+3*y-1)/6).toNat
  have hk : x+3*y=6*(k:ℤ)+1 := by unfold k; omega
  rw [hk] at he
  have h1 : (t:ℤ)*(t+1)+8*(j:ℤ)^2+(k:ℤ)*(3*k+1)=2*n := by linarith
  have h2 : t*(t+1)+8*j^2+k*(3*k+1)=2*n := by exact_mod_cast h1
  have := triangular t
  exact ⟨t,j,k,by rw [show (2*j)^2=4*j^2 by ring];omega⟩

theorem nonsquare_major {n : ℕ} (hs : ¬ Squarefree (6*n+1)) :
    ∃ t j k : ℕ, t*(t+1)/2+(2*j)^2+k*(3*k+1)/2=n := by
  obtain ⟨x,y,z,hq,hx,hr⟩ := both PentaSeed.three_squares (n:=6*n+1) (r:=1)
    (by omega) hs (by omega)
  push_cast at hq
  exact major (x:=x) (y:=|y|) (z:=z) (by rw [sq_abs]; exact hq) hr
    (by have := abs_nonneg y; omega)

open PentaOrbit

theorem sign_of_split {n : ℕ} {δ : ℤ} (hn : 5<n) (hs : Squarefree (6*n+1))
    (hδ : δ=1 ∨ δ= -1)
    (hp : (6*n+1)%5 = 2 ∨ (6*n+1)%5 = 3 ∨ (6*n+1)%7 = 3 ∨
      (6*n+1)%7 = 5 ∨ (6*n+1)%7 = 6) : success n δ := by
  obtain ⟨x,y,z,hq,_⟩ := forms PentaSeed.three_squares (m:=6*n+1) (by omega)
  push_cast at hq
  have h0 : x%3≠0 := by have := square3 x; omega
  by_cases hr : x%3=δ%3
  · exact orientedSplit hn hs hδ hp hq hr
  · exact orientedSplit (x:=-x) (y:=y) (z:=z) hn hs hδ hp
      (by rw [neg_sq]; exact hq) (by omega)

theorem both_signs {n : ℕ}
    (hp : n≤5 ∨ ¬ Squarefree (6*n+1) ∨ (6*n+1)%5 = 2 ∨ (6*n+1)%5 = 3 ∨
      (6*n+1)%7 = 3 ∨ (6*n+1)%7 = 5 ∨ (6*n+1)%7 = 6) :
    (∃ t j k : ℕ, t*(t+1)/2+(2*j)^2+k*(3*k-1)/2=n) ∧
    (∃ t j k : ℕ, t*(t+1)/2+(2*j)^2+k*(3*k+1)/2=n) := by
  by_cases hn : n ≤ 5
  · have a : ∀ m : Fin 6,
        (∃ t j k : Fin 4, t.val*(t.val+1)/2+(2*j.val)^2+k.val*(3*k.val-1)/2=m.val) ∧
        (∃ t j k : Fin 4, t.val*(t.val+1)/2+(2*j.val)^2+k.val*(3*k.val+1)/2=m.val) := by
      decide +kernel
    obtain ⟨⟨t,j,k,e⟩,⟨t',j',k',e'⟩⟩ := a ⟨n,by omega⟩
    exact ⟨⟨t.val,j.val,k.val,e⟩,t'.val,j'.val,k'.val,e'⟩
  by_cases hs : Squarefree (6*n+1)
  · have hr := (hp.resolve_left hn).resolve_left (not_not.mpr hs)
    obtain ⟨x,y,z,hq,hx,b⟩ := sign_of_split (by omega) hs (δ:=1) (by decide) hr
    obtain ⟨u,v,w,hq',hu,b'⟩ := sign_of_split (by omega) hs (δ:= -1) (by decide) hr
    exact ⟨minor hq (by omega) (by omega),major hq' (by omega) b'⟩
  · exact ⟨nonsquare_minor hs,nonsquare_major hs⟩

theorem counted {n t j k : ℕ}
    (h : t*(t+1)/2+(2*j)^2+k*(3*k+1)/2=n) :
    0 < OMA.S_oeis_a254661.a n := by
  have ht : t ≤ t*(t+1)/2 := by
    have : 2*t ≤ t*(t+1) := by cases t <;> nlinarith
    omega
  have hj : j ≤ (2*j)^2 := by nlinarith
  have hk : k ≤ k*(3*k+1)/2 := by
    have : 2*k ≤ k*(3*k+1) := by cases k <;> nlinarith
    omega
  unfold OMA.S_oeis_a254661.a
  apply Finset.card_pos.mpr
  refine ⟨(t,j,k),Finset.mem_filter.mpr ⟨?_,h⟩⟩
  simp only [Finset.mem_product, Finset.mem_range]
  omega

theorem both_problems {n : ℕ}
    (hp : n≤5 ∨ ¬ Squarefree (6*n+1) ∨ (6*n+1)%5 = 2 ∨ (6*n+1)%5 = 3 ∨
      (6*n+1)%7 = 3 ∨ (6*n+1)%7 = 5 ∨ (6*n+1)%7 = 6) :
    (∃ t j k : ℕ, t*(t+1)/2+(2*j)^2+k*(3*k-1)/2=n) ∧
      0 < OMA.S_oeis_a254661.a n := by
  obtain ⟨a,t,j,k,h⟩ := both_signs hp
  exact ⟨a,counted h⟩

end OMA.R_oeis_a160325_R1_H2_R1.Pentagon
