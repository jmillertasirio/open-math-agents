import Forbid

/-!
# Counting admissible strings

Construct the lists backwards. Each time we prepend a symbol we
check whether the new prefix is forbidden. Tally computes just the
length, without materializing the lists. The growth estimate for
longer strings uses concatenation of two finite covers.
-/

namespace TriCount

def keep (T : Exclusions) : ℕ → List ℕ → List (List ℕ)
  | 0, w => if reject T w then [] else [w]
  | k+1, w => if reject T w then [] else
      keep T k (0::w) ++ keep T k (1::w) ++ keep T k (2::w)

def tally (T : Exclusions) : ℕ → List ℕ → ℕ
  | 0, w => if reject T w then 0 else 1
  | k+1, w => if reject T w then 0 else
      tally T k (0::w) + tally T k (1::w) + tally T k (2::w)

variable {T : Exclusions} {n l m a b : ℕ} {t : V}

theorem total (T : Exclusions) (k : ℕ) (w : List ℕ) : (keep T k w).length=tally T k w := by
  induction k generalizing w with
  | zero => rw [keep,tally];split <;> rfl
  | succ k ih =>
    rw [keep,tally]
    split
    · rfl
    simp only [List.length_append,ih]

theorem listed (j : valid T=true) (g : Gap n) (h : Point (radius n) t) (k l : ℕ) :
    marks (k+l) t ∈ keep T k (marks l (walk k t)) := by
  induction k generalizing l with
  | zero =>
    rw [walk,keep,survives j g h,if_neg (by decide : (false=true) → False),Nat.zero_add]
    exact List.mem_singleton.mpr rfl
  | succ k ih =>
    have q := ih (l+1)
    rw [show marks (l+1) (walk k t)=color (walk k t)::marks l (step (walk k t)) by rfl] at q
    have w := walk_pt k h
    rw [keep,survives j g (walk_pt (k+1) h),if_neg (by decide : (false=true) → False),
      walk,walk_step,List.mem_append,List.mem_append,show k+1+l=k+(l+1) by omega]
    have r := (marked w (mod4 n)).1
    rcases (show color (walk k t)=0 ∨ color (walk k t)=1 ∨ color (walk k t)=2 by omega)
      with e|e|e <;> rw [e] at q
    · exact Or.inl (Or.inl q)
    · exact Or.inl (Or.inr q)
    exact Or.inr q

def Bound (l a : ℕ) :=
  ∃ S : List (List ℕ), S.length≤a ∧
    ∀ n t, Gap n → Point (radius n) t → marks l t ∈ S

theorem finite (h : valid T=true) (s : tally T l []≤a) : Bound l a :=
  ⟨keep T l [],by rw [total];exact s,fun _ _ g p => listed h g p l 0⟩

theorem compose (x : Bound l a) (y : Bound m b) : Bound (l+m) (a*b) := by
  obtain ⟨S,s,h⟩ := x
  obtain ⟨U,u,k⟩ := y
  refine ⟨(S ×ˢ U).map (fun p => p.1++p.2),?_,?_⟩
  · rw [List.length_map,List.length_product]
    exact Nat.mul_le_mul s u
  intro n t g p
  rw [concat_trace]
  exact List.mem_map.mpr ⟨(_, _),List.mem_product.mpr ⟨h _ _ g p,k _ _ g (walk_pt l p)⟩,rfl⟩

end TriCount
