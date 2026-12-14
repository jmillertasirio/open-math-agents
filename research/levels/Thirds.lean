import Spin

/-!
# Recovering one base-three digit

The two legal directions modulo three and the point itself are
linearly independent. Consequently a vector perpendicular to all
three vanishes modulo three.
-/

namespace Levels.Sphere

def residue (a b c : Fin 3) : V := ⟨a.val,b.val,c.val⟩

set_option maxHeartbeats 6000000 in
theorem independent : ∀ x y z a b c : Fin 3,
    let v := residue x y z
    let w := residue a b c
    v.norm % 3 = 2 → v.dot w % 3 = 0 →
    (Valid v .x → Valid w .x) → (Valid v .y → Valid w .y) →
    (Valid v .z → Valid w .z) → (Valid v .all → Valid w .all) →
    w.x = 0 ∧ w.y = 0 ∧ w.z = 0 := by
  unfold Valid
  decide +kernel

def digit (x : ℤ) : Fin 3 := ⟨(x % 3).toNat, by omega⟩

def reduce (v : V) : V := residue (digit v.x) (digit v.y) (digit v.z)

theorem reduce_eq (v : V) : reduce v = ⟨v.x % 3, v.y % 3, v.z % 3⟩ := by
  simp only [reduce, residue, digit, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (3 : ℤ) ≠ 0))]

theorem reduce_dot (v w : V) : (reduce v).dot (reduce w) % 3 = v.dot w % 3 := by
  rw [reduce_eq, reduce_eq]
  simp only [V.dot]
  have a := Int.mul_emod v.x w.x 3
  have b := Int.mul_emod v.y w.y 3
  have c := Int.mul_emod v.z w.z 3
  omega

theorem reduce_valid (v : V) (i : Dir) : Valid (reduce v) i ↔ Valid v i := by
  rw [reduce_eq]
  cases i <;> simp only [Valid, normal, V.dot] <;> omega

theorem next_digit {v w : V} (n : v.norm % 3 = 2) (orth : v.dot w = 0) (a : Align v w) :
    ∃ u, w = V.smul 3 u := by
  have i : Align (reduce v) (reduce w) :=
    fun j t => (reduce_valid _ j).mpr (a j ((reduce_valid _ j).mp t))
  have u : (reduce v).norm % 3 = 2 := (reduce_dot v v).trans n
  have r : (reduce v).dot (reduce w) % 3 = 0 := by rw [reduce_dot, orth]; decide
  have s : (reduce w).x = 0 ∧ (reduce w).y = 0 ∧ (reduce w).z = 0 :=
    independent (digit v.x) (digit v.y) (digit v.z) (digit w.x) (digit w.y) (digit w.z) u r
      (i .x) (i .y) (i .z) (i .all)
  rw [reduce_eq] at s
  simp only at s
  exact ⟨⟨w.x / 3, w.y / 3, w.z / 3⟩, by apply V.ext <;> simp only [V.smul] <;> omega⟩

theorem valid_of_step {v w : V} {i : Dir} (e : flip i v = V.smul 3 w) : Valid v i := by
  have u := congrArg V.x e
  cases i <;> simp only [Valid, normal, V.dot, V.smul, flip, V.sub] at * <;> omega

end Levels.Sphere
