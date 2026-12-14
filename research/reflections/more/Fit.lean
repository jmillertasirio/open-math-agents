import Counts

/-!
# Admissible segments of an orbit

Localize the word count to a segment on which the cone condition
holds. Outside this segment a representation is allowed.
-/

namespace Multiplicity

open TriCount

def Fits (l : ℕ) (t : V) := ∀ j, j<l → Cone (color (walk j t)) (walk j t)

variable {n l k a b m : ℕ} {t u v : V} {A : M} {L : List V} {T : Exclusions}

theorem first_fit (p : Fits (l+1) t) : Cone (color t) t := p 0 (by omega)

theorem tail_fit (p : Fits (l+1) t) : Fits l (step t) := by
  intro i h
  exact p (i+1) (by omega)

theorem after_fit (k l : ℕ) (p : Fits (k+l) t) : Fits l (walk k t) := by
  induction k generalizing t with
  | zero => simpa [walk] using p
  | succ k ih =>
    rw [Nat.succ_add] at p
    exact ih (tail_fit p)

theorem first_part (k l : ℕ) (p : Fits (k+l) t) : Fits k t :=
  fun j h => p j (by omega)

theorem transfer_at (a : Point (radius n) v)
    (p : Picture A t v) (l : Light L t)
    (c : check T (color v) A L=true) (k : ℕ) (g : Fits (k+1) v) :
    reject T (marks k (step v))=false := by
  induction T generalizing A L v k with
  | o => simp [reject]
  | f s =>
    have r := append_light l (first_fit g) p
    exact (refute r c).elim
  | b x y z ix iy iz =>
    cases k with
    | zero => simp [marks,reject]
    | succ k =>
      have r := append_light l (first_fit g) p
      have w := follow a p
      simp only [check,Bool.and_eq_true] at c
      rw [marks,reject]
      rw [←recover a] at w
      have lo := (marked (step_point a) (mod4 n)).1
      split
      · rename_i i
        refine ix (step_point a) w r ?_ _ (tail_fit g)
        rw [i]
        exact c.1.1
      split
      · rename_i i
        refine iy (step_point a) w r ?_ _ (tail_fit g)
        rw [i]
        exact c.1.2
      refine iz (step_point a) w r ?_ _ (tail_fit g)
      rw [show color (step v)=2 by omega]
      exact c.2

theorem survives_at (h : valid T=true) (a : Point (radius n) t) (k : ℕ) (g : Fits k t) :
    reject T (marks k t)=false := by
  cases T with
  | o | f => simp [valid] at h
  | b x y z =>
    cases k with
    | zero => simp [marks,reject]
    | succ k =>
      have lo := (marked a (mod4 n)).1
      have l : Light [] t := by simp [Light]
      simp only [valid,Bool.and_eq_true] at h
      rw [marks,reject]
      split
      · refine transfer_at a (start t) l ?_ k g
        rw [show color t=0 by assumption]
        exact h.1.1
      split
      · refine transfer_at a (start t) l ?_ k g
        rw [show color t=1 by assumption]
        exact h.1.2
      refine transfer_at a (start t) l ?_ k g
      rw [show color t=2 by omega]
      exact h.2

theorem listed_at (j : valid T=true) (h : Point (radius n) t) (k l : ℕ) (g : Fits (k+l) t) :
    marks (k+l) t ∈ keep T k (marks l (walk k t)) := by
  induction k generalizing l with
  | zero =>
    rw [walk,keep,survives_at j h l (by simpa using g),if_neg (by decide : (false=true) → False),Nat.zero_add]
    exact List.mem_singleton.mpr rfl
  | succ k ih =>
    have q := ih (l+1) (by rwa [show k+(l+1)=k+1+l by omega])
    rw [show marks (l+1) (walk k t)=color (walk k t)::marks l (step (walk k t)) by rfl] at q
    have w := walk_pt k h
    rw [keep,survives_at j (walk_pt (k+1) h) l (after_fit (k+1) l g),if_neg (by decide : (false=true) → False),
      walk,walk_step,List.mem_append,List.mem_append,show k+1+l=k+(l+1) by omega]
    have r := (marked w (mod4 n)).1
    rcases (show color (walk k t)=0 ∨ color (walk k t)=1 ∨ color (walk k t)=2 by omega)
      with e|e|e <;> rw [e] at q
    · exact Or.inl (Or.inl q)
    · exact Or.inl (Or.inr q)
    exact Or.inr q

def Size (l a : ℕ) :=
  ∃ S : List (List ℕ), S.length≤a ∧
    ∀ n t, Fits l t → Point (radius n) t → marks l t ∈ S

theorem available (c : tally rules l []≤a) : Size l a := by
  refine ⟨keep rules l [],by rw [total];exact c,?_⟩
  intro n t g p
  exact listed_at approved p l 0 g

theorem chunk (u : l≤39) (v : (collect rules 39 [] / base^l)%base ≤ a) : Size l a := by
  rw [packed,unpack _ u] at v
  · exact available v
  intro i w
  exact lt_of_le_of_lt ((gross rules i []).trans
    (Nat.pow_le_pow_right (by decide) w)) (by decide)

theorem join_size (x : Size l a) (y : Size m b) : Size (l+m) (a*b) := by
  obtain ⟨S,s,h⟩ := x
  obtain ⟨U,u,k⟩ := y
  refine ⟨(S ×ˢ U).map (fun p => p.1++p.2),?_,?_⟩
  · rw [List.length_map,List.length_product]
    exact Nat.mul_le_mul s u
  intro n t g p
  rw [concat_trace]
  exact List.mem_map.mpr ⟨(_, _),List.mem_product.mpr ⟨h _ _ (first_part l m g) p,k _ _ (after_fit l m g) (walk_pt l p)⟩,rfl⟩

end Multiplicity
