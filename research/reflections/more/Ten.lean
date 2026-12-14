import Walk

/-!
# A bit-parallel lower bound for the number of distinct square indices

Run a small saturating counter at each possible offset, using one integer
per bit plane. The fifth plane is latched when the counter reaches ten.
-/

namespace Multiplicity

def Supports (n y : ℕ) := ∃ i k : ℕ, i*(i+1)/2+y^2+k*(3*k-1)/2=n

def Many (n : ℕ) := ∃ S : Finset ℕ, 10≤S.card ∧ ∀ y∈S, Supports n y

structure Lanes where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  done : ℕ

def increment (A s : ℕ) (u : Lanes) : Lanes :=
  let a := u.a >>> s
  let b := u.b >>> s
  let c := u.c >>> s
  let d := u.d >>> s
  let p := a &&& A
  let q := b &&& p
  let r := c &&& q
  ⟨a ^^^ A, b ^^^ p, c ^^^ q, d ||| r, (u.done >>> s) ||| (d &&& p)⟩

def value (a b c d e : Bool) : ℕ :=
  if e then 10 else a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat

def count (u : Lanes) (n : ℕ) :=
  value (u.a.testBit n) (u.b.testBit n) (u.c.testBit n)
    (u.d.testBit n) (u.done.testBit n)

theorem truth : ∀ a b c d e f : Bool,
    value (a ^^ f) (b ^^ (a && f)) (c ^^ (b && (a && f)))
      (d || (c && (b && (a && f)))) (e || (d && (a && f))) ≤
        value a b c d e + f.toNat := by decide +kernel

theorem score (A s : ℕ) (u : Lanes) (n : ℕ) :
    count (increment A s u) n ≤ count u (s+n)+(A.testBit n).toNat := by
  simp only [count,increment,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_xor]
  exact truth _ _ _ _ _ _

theorem band {b k i x j d : ℕ} :
    let tri := fun t : ℕ => t*(t+1)/2
    let pen := fun z : ℕ => z*(3*z-1)/2
    let width := fun y : ℕ => (2*y+1)
    let low := fun r : ℕ => (1 <<< r) - 1
    let T : ℕ → ℕ := Nat.rec 1 (fun r t => t ||| (1 <<< tri (r+1)))
    let P : ℕ → ℕ := Nat.rec (T x) (fun r t => t ||| (T x <<< pen (r+1)))
    let A := P j &&& low d
    let B : ℕ → Lanes := Nat.rec ⟨A,0,0,0,0⟩ (fun r t => increment A (width (b+r)) t)
    let ok : ℕ → Bool := Nat.rec true (fun r h =>
      let w := low (width (b+r))
      (decide (r<k) || (w &&& (B r).done) == w) && h)
    ok i → ∀ n : ℕ, (b+k)^2≤n → n<(b+i)^2 →
      Many n := by
  intro tri pen width low T P A B ok
  have ts (l n : ℕ) (h : (T l).testBit n) : ∃ t, tri t=n := by
    induction l with
    | zero =>
      change Nat.testBit 1 n at h
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨0,h.symm⟩
    | succ l ih =>
      rw [show T (l+1)=T l ||| (1 <<< tri (l+1)) from rfl,
        Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
          Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        exact ⟨l+1,by omega⟩
  have ps (l n : ℕ) (h : (P l).testBit n) : ∃ t z, tri t+pen z=n := by
    induction l with
    | zero =>
      obtain ⟨t,ht⟩ := ts x n h
      exact ⟨t,0,ht⟩
    | succ l ih =>
      rw [show P (l+1)=P l ||| (T x <<< pen (l+1)) from rfl,
        Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨t,ht⟩ := ts _ _ h.2
        exact ⟨t,l+1,by omega⟩
  have pa {n : ℕ} (h : A.testBit n) (y : ℕ) : Supports (y^2+n) y := by
    rw [show A=P j &&& low d from rfl,Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨t,z,he⟩ := ps j n h.1
    unfold tri pen at he
    exact ⟨t,z,by omega⟩
  have jump (y n : ℕ) : y^2+(width y+n)=(y+1)^2+n := by
    unfold width;ring
  have pb (l n : ℕ) : ∃ S : Finset ℕ, count (B l) n≤S.card ∧
      ∀ y∈S, y≤b+l ∧ Supports ((b+l)^2+n) y := by
    induction l generalizing n with
    | zero =>
      cases h : A.testBit n
      · exact ⟨∅,by simp [B,count,value,h],by simp⟩
      exact ⟨{b},by simp [B,count,value,h],by simpa using pa h b⟩
    | succ l ih =>
      obtain ⟨S,p,q⟩ := ih (width (b+l)+n)
      simp only [jump] at q
      rw [show B (l+1)=increment A (width (b+l)) (B l) by rfl]
      have w := score A (width (b+l)) (B l) n
      cases h : A.testBit n
      · rw [h] at w
        refine ⟨S,by simpa using w.trans (Nat.add_le_add_right p 0),?_⟩
        intro y i
        rw [←Nat.add_assoc]
        exact ⟨by have := (q y i).1; omega,(q y i).2⟩
      have f : b+l+1∉S := by
        intro e
        have := (q _ e).1
        omega
      refine ⟨insert (b+l+1) S,?_,?_⟩
      · rw [h] at w
        rw [Finset.card_insert_of_notMem f]
        exact w.trans (Nat.add_le_add_right p 1)
      intro y i
      rw [←Nat.add_assoc]
      rcases Finset.mem_insert.mp i with rfl|e
      · exact ⟨le_rfl,pa h _⟩
      exact ⟨by have := (q y e).1; omega,(q y e).2⟩
  intro hc
  induction i with
  | zero =>
    intro n hn he
    have := (Nat.pow_le_pow_left (show b+0≤b+k by omega) 2)
    omega
  | succ i ih =>
    rw [show ok (i+1)=((decide (i<k) ||
        (low (width (b+i)) &&& (B i).done) == low (width (b+i))) && ok i)
        from rfl,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    intro n hn he
    by_cases hi : n<(b+i)^2
    · exact ih hc.2 n hn hi
    have hk : ¬i<k := by
      intro g
      have := (Nat.pow_le_pow_left (show b+(i+1)≤b+k by omega) 2)
      omega
    let r := n-(b+i)^2
    have ht : r < width (b+i) := by
      have hw := jump (b+i) 0
      rw [← Nat.add_assoc] at he
      unfold r
      omega
    have low_bit : (low (width (b+i))).testBit r = true := by
      rw [show low (width (b+i))=(1 <<< width (b+i))-1 from rfl,
        Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true ht
    have eq := congrArg (fun u : ℕ => u.testBit r) (hc.1.resolve_left hk)
    simp only [Nat.testBit_and,low_bit,Bool.true_and] at eq
    rw [show n=(b+i)^2+r by unfold r;omega]
    obtain ⟨S,p,q⟩ := pb i r
    refine ⟨S,?_,fun y hy => (q y hy).2⟩
    simpa [count,value,eq] using p

end Multiplicity
