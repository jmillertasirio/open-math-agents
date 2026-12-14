import Words

/-!
# Reading only the even coordinate

Successive parity marks determine each digit. A string of 2k+1
marks therefore separates the points in the same range.
-/

namespace TriCount

def marks : ℕ → V → List ℕ
  | 0, _ => []
  | k+1, t => color t :: marks k (step t)

def diff (a b : ℕ) := (b+3-a)%3

variable {n k : ℕ} {t u : V}

theorem mark_unique {e : ℕ} (h : e<3) (a : Mark e t) : e=color t := by
  interval_cases e <;> norm_num [Mark,color] at a ⊢ <;> split_ifs <;> omega

theorem recover (a : Point (radius n) t) : diff (color t) (color (step t))=digit t := by
  obtain ⟨h,k⟩ := marked a (mod4 n)
  rw [←mark_unique (Nat.mod_lt _ (by decide : 0<3)) (next_mark h k)]
  have := digit_lt t
  unfold diff
  omega

theorem decode (a : Point (radius n) t) (b : Point (radius n) u)
    (h : marks (k+1) t=marks (k+1) u) : word k t=word k u := by
  induction k generalizing t u with
  | zero => rfl
  | succ k ih =>
    have un {x y : V} {l : ℕ} (e : marks (l+1) x=marks (l+1) y) :
        color x=color y ∧ marks l (step x)=marks l (step y) := by
      rw [marks,marks,List.cons.injEq] at e
      exact e
    have j := un h
    rw [word,word,List.cons.injEq]
    refine ⟨?_,ih (step_point a) (step_point b) j.2⟩
    rw [←recover a,←recover b,j.1,(un j.2).1]

theorem distinguishes (g : Gap n) (w : radius n<3*9^(k+1))
    (a : Point (radius n) t) (b : Point (radius n) u)
    (f : marks (2*k+1) t=marks (2*k+1) u) : t=u := by
  have h := marked a (mod4 n)
  have j := (marked b (mod4 n)).2
  have l := decode a b f
  rw [marks,marks,List.cons.injEq] at f
  rw [←f.1] at j
  exact separates g w a b h.1 h.2 j l

theorem concat_trace (k l : ℕ) (t : V) :
    marks (k+l) t=marks k t ++ marks l (walk k t) := by
  induction k generalizing t with
  | zero => simp [walk,marks]
  | succ k ih => rw [Nat.succ_add,marks,marks,walk,ih,List.cons_append]

end TriCount
