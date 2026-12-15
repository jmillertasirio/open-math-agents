import TallMoment

/-!
# Replacing the integral over switch positions by a finite sum

The lower end of each cell in a uniform grid gives a valid upper
cutoff for the length of the supporting list.
-/

namespace Gaps
namespace Tall
open Finset

def cut (B n j : ℕ) := (2*B-j)*n/(3*B-j)

def fits (B n m : ℕ) := (range B).filter (fun j => m ≤ cut B n j)

variable {m n h i B j : ℕ} {l : List ℕ}

theorem grid_cell (a : m ≤ n) (t : 0 < h) (e : h*m ≤ (2*h-i)*(n-m))
    (v : j < B) (r : j*h ≤ B*i) :
    m ≤ cut B n j := by
  have s : B*(2*h-i) ≤ h*(2*B-j) := by
    rw [Nat.mul_sub,Nat.mul_sub,show B*(2*h)=h*(2*B) by ring,Nat.mul_comm h j]
    omega
  have u : B*m ≤ (2*B-j)*(n-m) := by
    apply Nat.le_of_mul_le_mul_left _ t
    calc
      _ = B*(h*m) := by ring
      _ ≤ B*((2*h-i)*(n-m)) := Nat.mul_le_mul_left _ e
      _ = (B*(2*h-i))*(n-m) := by ring
      _ ≤ (h*(2*B-j))*(n-m) := Nat.mul_le_mul_right _ s
      _ = _ := by ring
  rw [cut,Nat.le_div_iff_mul_le (by omega),Nat.mul_comm m,
    show 3*B-j=B+(2*B-j) by omega,Nat.add_mul]
  apply le_trans (Nat.add_le_add_right u _)
  rw [← Nat.mul_add,Nat.sub_add_cancel a]

theorem last_rank (s : Finset ℕ) (a : ∀ j ∈ s, 0 < j) (e : 0 < s.card) :
    ∃ i ∈ s, s.card ≤ i := by
  have t : (Icc 1 (s.card-1)).card < s.card := by rw [Nat.card_Icc];omega
  obtain ⟨i,b,c⟩ := exists_mem_notMem_of_card_lt_card t
  rw [mem_Icc] at c
  have := a i b
  exact ⟨i,b,by omega⟩

theorem rank_grid (l : List ℕ) (B : ℕ) (a : l.sum ≤ n) :
    B * (ranks l 1 n).card ≤ (fits B n l.sum).card * (l.length-1) := by
  let s := ranks l 1 n
  let u := fits B n l.sum
  change B*s.card ≤ u.card*(l.length-1)
  by_contra! e
  have z : s.card ≤ l.length-1 := count_bound _ _ _
  have x : 0 < s.card := by
    by_contra! w
    rw [Nat.eq_zero_of_le_zero w,Nat.mul_zero] at e
    omega
  have y : u.card < B := by
    by_contra! b
    exact e.not_ge (Nat.mul_le_mul b z)
  have d : u.card < (range (u.card+1)).card := by simp
  obtain ⟨j,b,c⟩ := exists_mem_notMem_of_card_lt_card d
  rw [mem_range] at b
  have p : ∀ i ∈ s, 0 < i := fun _ v => (mem_Icc.mp (mem_filter.mp v).1).1
  obtain ⟨i,v,w⟩ := last_rank s p x
  have r := (mem_filter.mp v).2
  simp only [Nat.one_mul] at r
  apply c
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),grid_cell a (by omega) r
    (by omega) ?_⟩
  exact (Nat.mul_le_mul_right _ (show j ≤ u.card by omega)).trans
    (e.le.trans (Nat.mul_le_mul_left _ w))

end Tall
end Gaps
