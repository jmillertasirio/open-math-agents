import Ten

/-!
# Counting the original nonnegative representations

Keep a finite set of triples so that injections and bounds on fibers
can be used directly with the OEIS definition.
-/

namespace Multiplicity

abbrev Solution := ℕ × ℕ × ℕ

def valueOf (v : Solution) := v.1*(v.1+1)/2 + v.2.1^2 + v.2.2*(3*v.2.2-1)/2

def reps (n : ℕ) : Finset Solution :=
  let s := Finset.range (n+2)
  (s ×ˢ s ×ˢ s).filter (fun v => valueOf v=n)

theorem ordinary (k : ℕ) : Nat.polygonalNumber 5 k=k*(3*k-1)/2 := by
  cases k with
  | zero => rfl
  | succ k =>
    have h : (k+1)*(3*(k+1)-1)=3*(k+1)*k+2*(k+1) := by
      rw [show 3*(k+1)-1=3*k+2 by omega]
      ring
    unfold Nat.polygonalNumber
    rw [h]
    simp only [show 5-2=3 from rfl,Nat.add_sub_cancel]
    omega

theorem solution_count (n : ℕ) : (reps n).card = OeisA240088.a n := by
  unfold OeisA240088.a
  simp only [reps]
  rw [Finset.card_filter]
  simp only [Finset.sum_product,valueOf,ordinary,Nat.triangular]
  rfl

theorem member {n : ℕ} {x : Solution} : x ∈ reps n ↔ valueOf x=n := by
  obtain ⟨i,j,k⟩ := x
  simp only [reps]
  rw [Finset.mem_filter]
  simp only [Finset.mem_product,Finset.mem_range,valueOf]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have a : i ≤ i*(i+1)/2 := by
    cases i <;> simp only [Nat.le_div_iff_mul_le (show 0<2 by decide)] <;> nlinarith
  have b : j≤j^2 := Nat.le_self_pow (by decide) j
  have c : k≤k*(3*k-1)/2 := by
    rw [←ordinary]
    unfold Nat.polygonalNumber
    omega
  omega

theorem many_has_ten {n : ℕ} (h : Many n) : 10≤OeisA240088.a n := by
  obtain ⟨S,j,p⟩ := h
  have sub : S ⊆ (reps n).image (fun x => x.2.1) := by
    intro y hy
    obtain ⟨i,k,e⟩ := p y hy
    exact Finset.mem_image.mpr ⟨(i,y,k),member.mpr e,rfl⟩
  rw [←solution_count]
  exact j.trans ((Finset.card_le_card sub).trans Finset.card_image_le)

end Multiplicity
