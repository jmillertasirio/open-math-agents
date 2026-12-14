import Box

/-!
# A finite word distinguishes normalized representations

The two ends of a word supply congruences on either side of
the middle point. We read the word in one direction, then use
injectivity to recover the starting point.
-/

namespace TriCount

def walk : ℕ → V → V
  | 0, t => t
  | k+1, t => walk k (step t)

def word : ℕ → V → List ℕ
  | 0, _ => []
  | k+1, t => digit t :: word k (step t)

def finish : ℕ → List ℕ → ℕ
  | e, [] => e
  | e, i::w => finish (after e i) w

variable {N e k l n : ℕ} {t u : V}

theorem walk_step (k : ℕ) (t : V) : walk k (step t)=step (walk k t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => exact ih (step t)

theorem walk_pt (k : ℕ) (a : Point N t) : Point N (walk k t) := by
  induction k generalizing t with
  | zero => exact a
  | succ k ih => exact ih (step_point a)

theorem walk_inj (k : ℕ) (a : Point N t) (b : Point N u) (h : walk k t=walk k u) :
    t=u := by
  induction k generalizing t u with
  | zero => exact h
  | succ k ih => exact injective a b (ih (step_point a) (step_point b) h)

theorem final_mark (k : ℕ) (h : e<3) (w : Mark e t) :
    Mark (finish e (word k t)) (walk k t) := by
  induction k generalizing t e with
  | zero => exact w
  | succ k ih =>
    exact ih (t:=step t) (e:=after e (digit t))
      (Nat.mod_lt _ (by decide)) (next_mark h w)

theorem final_lt (w : List ℕ) (h : e<3) : finish e w < 3 := by
  induction w generalizing e with
  | nil => exact h
  | cons i w ih => exact ih (e:=after e i) (Nat.mod_lt _ (by decide))

theorem concat (k l : ℕ) (t : V) :
    word (k+l) t = word k t ++ word l (walk k t) := by
  induction k generalizing t with
  | zero => simp [walk,word]
  | succ k ih => rw [Nat.succ_add,word,word,walk,ih,List.cons_append]

theorem shorten (p : k≤l) (h : word l t=word l u) : word k t=word k u := by
  induction k generalizing t u l with
  | zero => rfl
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [word,word,List.cons.injEq] at h ⊢
      exact ⟨h.1,ih (by omega : k≤l) h.2⟩

theorem take_digit (p : k<l) (h : word l t=word l u) :
    digit (walk k t)=digit (walk k u) := by
  induction k generalizing t u l with
  | zero =>
    cases l with
    | zero => omega
    | succ l => rw [word,word,List.cons.injEq] at h;exact h.1
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [word,word,List.cons.injEq] at h
      exact ih (by omega : k<l) h.2

theorem middle (a : Point N t) (b : Point N u) (h : word (2*k) t=word (2*k) u) :
    Near (3^(k+1)) (walk k t) (walk k u) := by
  induction k generalizing t u with
  | zero =>
    have := a.a
    have := a.b
    have := a.c
    have := b.a
    have := b.b
    have := b.c
    change Near 3 t u
    unfold Near
    omega
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega] at h
    have h₀ := ih a b (shorten (by omega : 2*k≤2*k+1+1) h)
    have f := take_digit (by omega : k<2*k+1+1) h
    have splitword {t u : V} {m : ℕ} (eq : word (m+1) t=word (m+1) u) :
        digit t=digit u ∧ word m (step t)=word m (step u) := by
      rw [word,word,List.cons.injEq] at eq
      exact eq
    have h := splitword h
    have h₁ := ih (step_point a) (step_point b) (shorten (by omega : 2*k≤2*k+1) h.2)
    have g := take_digit (by omega : k<2*k+1) h.2
    have j := splitword h.2
    have h₂ := ih (step_point (step_point a)) (step_point (step_point b)) j.2
    simp only [walk_step] at h₁ h₂ g
    have l := walk_pt k a
    have r := walk_pt k b
    rw [walk,walk,walk_step,walk_step,pow_succ]
    exact raise (step_point l) (step_point r) (by positivity) h₁
      (deeper (step_point l) (step_point r) g h₁ h₂) (deepen l r f h₀ h₁)

theorem separates (g : Gap n) (w : radius n<3*9^(k+1))
    (a : Point (radius n) t) (b : Point (radius n) u)
    (p : e<3) (i : Mark e t) (j : Mark e u) (h : word (2*k) t=word (2*k) u) : t=u := by
  have l := walk_pt k a
  have r := walk_pt k b
  have z := final_mark k p i
  have v := final_mark k p j
  rw [←shorten (by omega : k≤2*k) h] at v
  apply walk_inj k a b
  refine unique l r z v (confined g l z) (confined g r v) (by positivity)
    ?_ ?_ (middle a b h)
  · exact Int.odd_iff.mp ((by decide : Odd (3:ℤ)).pow)
  rw [←pow_mul,mul_comm (k+1),pow_mul,show (3:ℤ)^2=9 by decide]
  exact_mod_cast w

end TriCount
