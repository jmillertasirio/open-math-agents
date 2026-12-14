import RRoutes

/-!
# Excluding a pair of consecutive cells

A residue class can force a transfer to another class without either
one admitting a sign contradiction by itself. Pull the second set of
linear forms back along that transfer and check both sets in one tree.
A tag of 31 introduces the second cell. Ordinary batches are unchanged.
-/

namespace Coupled.Ram

def collect (book : ℕ) (F : Grid) (c c' : Cell) (A : M) :
    ℕ → List M → ℕ → Option ℕ
  | 0, P, data => choosePair P [] 32 data
  | n+1, P, data =>
    let j := (retrieve book data).j
    let next := (data >>> 21)%2=1
    if legal F (if next then c' else c) j then
      let r := clause j.A data
      collect book F c c' A n ((if next then r.mul A else r)::P) (data >>> 22)
    else none

def link (F : Grid) (book bits : ℕ) (c : Cell) (data : ℕ) : Option ℕ :=
  let b := decode F.R (data%268435456)
  let p := retrieve book (data >>> 28)
  if check F bits c b p then
    collect book F c b p.j.A ((data >>> 48)%32) [] (data >>> 53)
  else none

def examine (F : Grid) (book bits : ℕ) (c : Cell) (data : ℕ) : Option ℕ :=
  if data%32=31 then link F book bits c (data >>> 5)
  else sweep F book bits c data

def scan (F : Grid) (book : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, bits, _ => some bits
  | n+1, bits, data =>
    let c := decode F.R (data%268435456)
    if member F c then
      match examine F book bits c (data >>> 28) with
      | some t => scan F book n (write F bits c) t
      | none => none
    else none

theorem pull_negative {r t y : V} {A : M} {d : ℤ}
    (e : A.ev t=y.scale d) (pos : 0<d) (h : r.dot (y.scale (-1)) < 0) :
    (r.row A).dot (t.scale (-1)) < 0 := by
  have w : (r.row A).dot t = r.dot (A.ev t) := by
    simp only [V.row,M.c₁,M.c₂,M.c₃,M.ev,V.dot]
    ring
  rw [dot_right,w,e,dot_right,mul_left_comm]
  rw [← dot_right]
  exact mul_neg_of_pos_of_neg pos h

theorem collect_false {book data output n m : ℕ} {F : Grid} {c c' : Cell}
    {t y : V} {A : M} {d : ℤ} {P : List M}
    (g : Data n F) (bad : Failure n) (p : Point n t) (s : Holds F c t)
    (p' : Point n y) (s' : Holds F c' y) (e : A.ev t=y.scale d) (pos : 0<d)
    (ok : collect book F c c' A m P data = some output)
    (h : ∀ B ∈ P, B.v.dot (t.scale (-1)) < 0 ∨ B.w.dot (t.scale (-1)) < 0) : False := by
  induction m generalizing P data with
  | zero =>
    rw [collect] at ok
    exact impossible_tree h ok (by simp [Negative])
  | succ m ih =>
    rw [collect] at ok
    dsimp only at ok
    split at ok
    · split at ok
      · rename_i z
        apply ih ok
        intro B hB
        rcases List.mem_cons.mp hB with rfl|u
        · exact (clause_bad g bad p' s' z data).imp
            (pull_negative e pos) (pull_negative e pos)
        · exact h B u
      · contradiction
    · split at ok
      · rename_i z
        apply ih ok
        intro B hB
        rcases List.mem_cons.mp hB with rfl|u
        · exact clause_bad g bad p s z data
        · exact h B u
      · contradiction

theorem examine_sound {book bits n data out : ℕ} {F : Grid} {c : Cell}
    (g : Data n F) (bad : Failure n) (h : Valid n F bits)
    (e : examine F book bits c data = some out) : Blocked n F c := by
  unfold examine at e
  split at e
  · intro t p a
    unfold link at e
    dsimp only at e
    split at e
    · rename_i z
      obtain ⟨y,py,eq,_,hy⟩ := checked g h p a z
      simp only [check,Bool.and_eq_true] at z
      have pos := (transport g p a z.1).1
      exact collect_false g bad p a py hy eq pos e (by simp)
    · contradiction
  · exact sweep_sound g bad h e

theorem scan_sound {book n k bits data out : ℕ} {F : Grid} (g : Data n F)
    (bad : Failure n) (h : Valid n F bits)
    (e : scan F book k bits data = some out) : Valid n F out := by
  induction k generalizing bits data with
  | zero =>
    simp only [scan, Option.some.injEq] at e
    exact e ▸ h
  | succ k ih =>
    rw [scan] at e
    split at e
    · rename_i l
      split at e
      · rename_i t u
        exact ih (store g h (inside l) (examine_sound g bad h u)) e
      · contradiction
    · contradiction

end Coupled.Ram
