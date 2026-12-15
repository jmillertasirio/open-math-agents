import Links

/-!
# Contracting a subset of the links

Each selected link joins its right endpoint to its predecessor. The
leftmost point of each component is exactly a position outside the
selected set. All operations here also apply to an empty set of marks.
-/

namespace Gaps
namespace Script
open Finset

def anchor (J : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if i+1 ∈ J then anchor J i else i+1

def roots (f : ℕ) (J : Finset ℕ) := range f \ J

variable {f m i : ℕ} {J : Finset ℕ} {u : ℕ → ℕ}

theorem anchor_le (J : Finset ℕ) (i : ℕ) : anchor J i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [anchor]
    split
    · exact Nat.le_succ_of_le ih
    exact le_rfl

theorem anchor_free (h : 0 ∉ J) (i : ℕ) : anchor J i ∉ J := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [anchor]
    split <;> assumption

theorem anchor_self (h : i ∉ J) : anchor J i = i := by
  cases i
  · rfl
  rw [anchor,if_neg h]

theorem anchor_left (h : 0 < i) (a : i ∈ J) : anchor J (i-1) = anchor J i := by
  cases i
  · contradiction
  symm
  rw [anchor,if_pos a,Nat.add_sub_cancel]

theorem anchor_mem (h : 0 ∉ J) (a : i < f) : anchor J i ∈ roots f J :=
  mem_sdiff.mpr ⟨mem_range.mpr (lt_of_le_of_lt (anchor_le J i) a),anchor_free h i⟩

theorem tied_anchor (h : Tied J u) (i : ℕ) : u (anchor J i) = u i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [anchor]
    split
    next a => exact ih.trans (h (i+1) a)
    next => rfl

abbrev Free (f m : ℕ) (J : Finset ℕ) := ↥(roots f J) → Fin (m+1)

def pull (h : 0 ∉ J) (x : Free f m J) : Labels f m :=
  fun i => x ⟨anchor J i.val,anchor_mem h i.isLt⟩

theorem pull_value (h : 0 ∉ J) (x : Free f m J) (a : i < f) :
    val (pull h x) i = (x ⟨anchor J i,anchor_mem h a⟩).val :=
  value _ a

theorem pull_free (h : 0 ∉ J) (x : Free f m J) (a : i ∈ roots f J) :
    val (pull h x) i = (x ⟨i,a⟩).val := by
  obtain ⟨b,c⟩ := mem_sdiff.mp a
  rw [pull_value h x (mem_range.mp b)]
  have e : (⟨anchor J i,anchor_mem h (mem_range.mp b)⟩ : ↥(roots f J)) =
      ⟨i,a⟩ := Subtype.ext (anchor_self c)
  rw [e]

theorem pull_tied (h : 0 ∉ J) (small : J ⊆ range f) (x : Free f m J) :
    Tied J (val (pull h x)) := by
  intro i a
  have k := mem_range.mp (small a)
  have p : 0 < i := Nat.pos_of_ne_zero (fun e => h (e ▸ a))
  have b : i-1 < f := by omega
  rw [pull_value h x b,pull_value h x k]
  have e : (⟨anchor J (i-1),anchor_mem h b⟩ : ↥(roots f J)) =
      ⟨anchor J i,anchor_mem h k⟩ := Subtype.ext (anchor_left p a)
  rw [e]

theorem pull_inj (h : 0 ∉ J) (x y : Free f m J) (a : pull h x = pull h y) :
    x = y := by
  funext i
  apply Fin.ext
  rw [← pull_free h x i.property,← pull_free h y i.property,a]

theorem pull_surj (h : 0 ∉ J) (y : Labels f m) (b : Tied J (val y)) :
    ∃ x : Free f m J, pull h x = y := by
  let x : Free f m J := fun r => y ⟨r.val,mem_range.mp (mem_sdiff.mp r.property).1⟩
  refine ⟨x,?_⟩
  funext i
  apply Fin.ext
  have e := tied_anchor b i.val
  rw [value _ (lt_of_le_of_lt (anchor_le J i.val) i.isLt),value _ i.isLt] at e
  exact e

def mass (w : ℕ → ℕ) (f : ℕ) (J : Finset ℕ) (r : ℕ) : ℕ :=
  ∑ i ∈ range f with anchor J i = r, w i

theorem collapse (w a : ℕ → ℕ) (f : ℕ) (h : 0 ∉ J) (e : Tied J u) :
    ∑ i ∈ range f, w i * a (u i) =
      ∑ r ∈ roots f J, mass w f J r * a (u r) := by
  have b : ∀ i ∈ range f, anchor J i ∈ roots f J :=
    fun _ t => anchor_mem h (mem_range.mp t)
  rw [← sum_fiberwise_of_maps_to b (fun i => w i * a (u i))]
  apply sum_congr rfl
  intro r _
  rw [mass,sum_mul]
  apply sum_congr rfl
  intro i t
  rw [← (mem_filter.mp t).2,tied_anchor e i]

end Script
end Gaps
