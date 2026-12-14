import Covers

/-!
# Extending the certificates to all signs and coordinate orders
-/

namespace Levels.Sphere

variable {g : Zone} {v : V}

theorem Guided.map (h : Guided g v) (f : V → V)
    (i : ∀ x y, (f x).dot (f y) = x.dot y) (j : ∀ x y, Align x y → Align (f x) (f y)) :
    Guided g (f v) := by
  obtain ⟨a, r, s, t⟩ := h
  have norm (x : V) : (f x).norm = x.norm := i x x
  exact ⟨f a, by simpa only [Axis, norm] using r, by simpa only [Near, norm, i] using s, j _ _ t⟩

theorem Guided.swap (h : Guided g v) : Guided g ⟨v.y, v.x, v.z⟩ := by
  apply h.map (fun u => ⟨u.y, u.x, u.z⟩)
  · intro x y
    simp only [V.dot]
    ring
  intro u w e i
  have a := e .x
  have b := e .y
  have c := e .z
  have d := e .all
  cases i <;> simp only [Valid, V.dot, normal] at * <;> omega

theorem Guided.last (h : Guided g v) : Guided g ⟨v.x, v.z, v.y⟩ := by
  apply h.map (fun u => ⟨u.x, u.z, u.y⟩)
  · intro x y
    simp only [V.dot]
    ring
  intro u w e i
  have a := e .x
  have b := e .y
  have c := e .z
  have d := e .all
  cases i <;> simp only [Valid, V.dot, normal] at * <;> omega

theorem Guided.neg (h : Guided g v) : Guided g ⟨-v.x, v.y, v.z⟩ := by
  apply h.map (fun u => ⟨-u.x, u.y, u.z⟩)
  · intro x y
    simp [V.dot]
  intro u w e i
  have a := e .x
  have b := e .y
  have c := e .z
  have d := e .all
  cases i <;> simp only [Valid, V.dot, normal] at * <;> omega

theorem Guided.restore {x y z : ℤ} (h : Guided g ⟨|x|,y,z⟩) : Guided g ⟨x,y,z⟩ := by
  rcases le_total 0 x with i|i
  · rwa [abs_of_nonneg i] at h
  rw [abs_of_nonpos i] at h
  simpa only [neg_neg] using h.neg

theorem all_points (cert : Cert g) (h : Fails g v) : Guided g v := by
  obtain ⟨a, b, c, i, j, s⟩ := OMA.R_OeisA160324_conjecture4_R1_H2_R2.Bands.rearrange
    v.x.natAbs v.y.natAbs v.z.natAbs
  let t : V := ⟨a,b,c⟩
  have e : t.norm = v.norm := by
    have n := OMA.R_OeisA160324_conjecture4_R1_H2_R2.Bands.perm_norm s
    zify at n
    simpa only [norm_sq, t, sq_abs] using n
  obtain ⟨w, r, u, p, _⟩ := cert t (by unfold t; simp) (by unfold t; simp [i]) (by unfold t; simp [j])
    (h.move e)
  have A : Guided g t := ⟨w, r, u, p⟩
  have B : Guided g ⟨|v.x|,|v.y|,|v.z|⟩ := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
    rcases s with ⟨p, q, r⟩|⟨p, q, r⟩|⟨p, q, r⟩|⟨p, q, r⟩|⟨p, q, r⟩|⟨p, q, r⟩ <;>
      rw [p, q, r]
    · exact A
    · exact A.last
    · exact A.swap
    · exact A.swap.last
    · exact A.last.swap
    exact A.swap.last.swap
  have C := B.restore
  have D := C.swap.restore.swap
  exact D.last.swap.restore.swap.last

end Levels.Sphere
