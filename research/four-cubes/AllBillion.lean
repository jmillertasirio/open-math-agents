import ClassicalParts
import InfiniteBillion

/-!
# Infinitely many representations for every signed integer through one billion

ClassicalParts uses the existing formalization by justusklocke-cloud,
https://github.com/lefttosolve2/open-math-agents/blob/e62fb166ad1861145a3e8b0c50d08538937a98d8/proofs/mo-289554.lean#L3-L895
The check script builds it from the declarations in this checkout.
That proof handles the nonexceptional residue classes without a size bound.
InfiniteBillion provides the stronger statement for the two exceptional
classes up to the stated limit.
-/

namespace FourCubes

open OMA.FourCubesResidues

private theorem signFlip {n : ℤ} (h : (Fiber (-n)).Infinite) : (Fiber n).Infinite := by
  let f (v : ℤ × ℤ × ℤ × ℤ) := (-v.1,-v.2.1,-v.2.2.1,-v.2.2.2)
  have inv : Function.Involutive f := by
    rintro ⟨a,b,c,d⟩
    simp [f]
  apply ((Set.infinite_image_iff inv.injective.injOn).mpr h).mono
  rintro _ ⟨v,hv,rfl⟩
  simp only [Fiber,Set.mem_ofPred,f] at hv ⊢
  linear_combination -hv

/-- The known nonexceptional cases in the same format as the signed question. -/
theorem classicalCases (n : ℤ) (h4 : n%9≠4) (h5 : n%9≠5) :
    {v : Fin 4 → ℤ | (∑ i, v i^3)=n}.Infinite := by
  have h : (Fiber n).Infinite := by
    by_cases h : n%3=0 ∨ n%18=1 ∨ n%18=7 ∨ n%18=8
    · exact proved_h1 n h
    by_cases h' : (-n)%3=0 ∨ (-n)%18=1 ∨ (-n)%18=7 ∨ (-n)%18=8
    · exact signFlip (proved_h1 (-n) h')
    by_cases two : n%18=2
    · exact OMA.FourCubesDivisible.proved_h2 n two
    exact signFlip (OMA.FourCubesDivisible.proved_h2 (-n) (by omega))
  let f (v : ℤ × ℤ × ℤ × ℤ) := ![v.1,v.2.1,v.2.2.1,v.2.2.2]
  let g (v : Fin 4 → ℤ) := (v 0,v 1,v 2,v 3)
  have gf : Function.LeftInverse g f := fun _ => rfl
  apply ((Set.infinite_image_iff gf.injective.injOn).mpr h).mono
  rintro _ ⟨v,hv,rfl⟩
  change (∑ i, f v i ^ 3)=n
  rw [Fin.sum_univ_four]
  exact hv

/-- Every integer n with |n| at most one billion has infinitely many
representations as a sum of four cubes of integers. -/
theorem allThroughBillion (n : ℤ) (bound : n.natAbs ≤ 1000000000) :
    {v : Fin 4 → ℤ | (∑ i, v i^3)=n}.Infinite := by
  by_cases res : n%9=4 ∨ n%9=5
  · exact (MixedPairs.infinite n bound res).mono (fun _ hv => hv.1)
  · exact classicalCases n (by tauto) (by tauto)

#print axioms classicalCases
#print axioms allThroughBillion

end FourCubes
