import Criteria
import Prime13

/-! Combining the congruence criteria. -/
namespace NaturalIndices

def Extra (n : ℕ) : Prop := (12*(n:ℤ)+2)%13∈([1,3,4,9,10,12] : List ℤ)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
theorem square455 {n : ℕ}
    (h : (6*n+1)%35∈[0,14,15,21,25,30] ∨ (6*n+1)%35∈[1,4,9,11,16,29])
    (g : ¬Extra n) : IsSquare (6*(n:ZMod 455)+1) := by
  have check : ∀ r : Fin 455, (r.val%35∈[0,14,15,21,25,30] ∨ r.val%35∈[1,4,9,11,16,29]) →
      (2*r.val)%13∉[1,3,4,9,10,12] → ∃ j : Fin 455, r.val=j.val*j.val%455 := by
    decide +kernel
  let u := (6*n+1)%455
  have f : u%35=(6*n+1)%35 := by dsimp [u];omega
  have k : ((2*u%13:ℕ):ℤ)=(12*(n:ℤ)+2)%13 := by dsimp [u];omega
  have l : (2*u)%13∉[1,3,4,9,10,12] := by
    intro t
    apply g
    unfold Extra
    rw [←k]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t ⊢
    omega
  obtain ⟨j,hj⟩ := check ⟨u,Nat.mod_lt _ (by decide)⟩ (by dsimp only;rw [f];exact h) l
  have eq := congrArg (fun x : ℕ => (x:ZMod 455)) hj
  change (((6*n+1)%455:ℕ):ZMod 455)=((j.val*j.val%455:ℕ):ZMod 455) at eq
  rw [ZMod.natCast_mod,ZMod.natCast_mod] at eq
  push_cast at eq
  exact ⟨j.val,eq⟩


theorem thirteen {n : ℕ} (h : Extra n) : 0<OeisA160324.a n := Projective.Prime13.solve h

theorem through455 {n : ℕ} (h : ¬IsSquare (6*(n:ZMod 455)+1)) : 0<OeisA160324.a n := by
  by_cases d : Extra n
  · exact thirteen d
  rcases OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2.Ordinary456.residual n with g|⟨_,r⟩
  · exact OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2.Ordinary456.counted g
  exact (h (square455 r d)).elim

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem size455 : ((Finset.univ : Finset (ZMod 455)).image (fun i => i*i)).card=84 := by
  decide +kernel


def base : Window 35 := join (single 5) (single 7) (by decide)

theorem base_ok : base.proved := by
  have table : ∀ i : Fin 35, (i.val:ZMod 35)∉base.rest →
      i.val∈[1,2,3,5,6,7,9,10,11,12,16,17,19,21,22,23,24,26,27,30,31,32,33] := by
    decide +kernel
  intro n h
  apply on_classes
  have f := table ⟨n%35,by omega⟩
  dsimp only at f
  rw [ZMod.natCast_mod] at f
  exact f h

theorem base_size : base.rest.card=12 := by decide +kernel

end NaturalIndices
