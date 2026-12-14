import Tally

/-!
# From words back to ordered, signed representations

At norm 12n+2, exactly one coordinate is a multiple of 3. Rotate
it to the end and adjust the signs of the other two coordinates.
Each normalized point therefore accounts for at most twelve triples.
-/

namespace TriCount

abbrev Triple := ℤ × ℤ × ℤ

def cyclic (x y z : ℤ) : List Triple := [(x,y,z),(z,x,y),(y,z,x)]

def orbit (t : V) : List Triple :=
  cyclic t.x t.y t.z ++ cyclic (-t.x) t.y t.z ++
    cyclic t.x (-t.y) t.z ++ cyclic (-t.x) (-t.y) t.z

def On (N : ℕ) (u : Triple) := u.1^2+u.2.1^2+u.2.2^2=N

variable {n k a : ℕ}

theorem signs {x y z : ℤ} (s : x^2+y^2+z^2=radius n)
    (a : x%3≠0) (b : y%3≠0) (c : z%3=0) :
    ∃ t, Point (radius n) t ∧ ∀ u ∈ cyclic x y z, u ∈ orbit t := by
  rcases (show x%3=1 ∨ (-x)%3=1 by omega) with p|p <;>
    rcases (show y%3=2 ∨ (-y)%3=2 by omega) with r|r
  · refine ⟨⟨x,y,z⟩,⟨s,p,r,c⟩,fun u h => ?_⟩
    simp only [orbit,List.mem_append]
    tauto
  · refine ⟨⟨x,-y,z⟩,⟨by simpa [Q] using s,p,r,c⟩,fun u h => ?_⟩
    simp only [orbit,List.mem_append,neg_neg]
    tauto
  · refine ⟨⟨-x,y,z⟩,⟨by simpa [Q] using s,p,r,c⟩,fun u h => ?_⟩
    simp only [orbit,List.mem_append,neg_neg]
    tauto
  refine ⟨⟨-x,-y,z⟩,⟨by simpa [Q] using s,p,r,c⟩,fun u h => ?_⟩
  simp only [orbit,List.mem_append,neg_neg]
  tauto

theorem normalize {u : Triple} (s : On (radius n) u) :
    ∃ t, Point (radius n) t ∧ u ∈ orbit t := by
  obtain ⟨x,y,z⟩ := u
  change x^2+y^2+z^2=radius n at s
  have only_one : (x%3≠0 ∧ y%3≠0 ∧ z%3=0) ∨
      (y%3≠0 ∧ z%3≠0 ∧ x%3=0) ∨ (z%3≠0 ∧ x%3≠0 ∧ y%3=0) := by
    have f := OMA.R_OeisA240088_conjecture_R3.square_mod_three x
    have g := OMA.R_OeisA240088_conjecture_R3.square_mod_three y
    have h := OMA.R_OeisA240088_conjecture_R3.square_mod_three z
    unfold radius at s
    split_ifs at f g h <;> omega
  rcases only_one with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · obtain ⟨t,h,w⟩ := signs s a b c
    exact ⟨t,h,w _ (by simp [cyclic])⟩
  · obtain ⟨t,h,w⟩ := signs (n:=n) (by linear_combination s) a b c
    exact ⟨t,h,w _ (by simp [cyclic])⟩
  obtain ⟨t,h,w⟩ := signs (n:=n) (by linear_combination s) a b c
  exact ⟨t,h,w _ (by simp [cyclic])⟩

theorem orbit_size (L : List (List ℕ)) (f : List ℕ → V) :
    (L.flatMap fun w => orbit (f w)).length = 12*L.length := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    change 12+12*L.length=12*(L.length+1)
    omega

theorem few (g : Gap n) (w : radius n<3*9^(k+1)) (c : Bound (2*k+1) a)
    (S : Finset Triple) (s : ∀ u ∈ S, On (radius n) u) : S.card≤12*a := by
  classical
  obtain ⟨L,l,r⟩ := c
  let f := fun v : List ℕ =>
    if h : ∃ t, Point (radius n) t ∧ marks (2*k+1) t=v then h.choose else (⟨0,0,0⟩ : V)
  have eq (t : V) (p : Point (radius n) t) : f (marks (2*k+1) t)=t := by
    have h : ∃ u, Point (radius n) u ∧ marks (2*k+1) u=marks (2*k+1) t := ⟨t,p,rfl⟩
    unfold f
    rw [dif_pos h]
    exact distinguishes g w h.choose_spec.1 p h.choose_spec.2
  let R := L.flatMap (fun v => orbit (f v))
  have sub : S ⊆ R.toFinset := by
    intro u h
    obtain ⟨t,p,q⟩ := normalize (s _ h)
    apply List.mem_toFinset.mpr
    exact List.mem_flatMap.mpr ⟨_,r n t g p,by rwa [eq t p]⟩
  refine (Finset.card_le_card sub).trans ((List.toFinset_card_le R).trans ?_)
  rw [show R.length=12*L.length from orbit_size L f]
  exact Nat.mul_le_mul_left _ l

end TriCount
