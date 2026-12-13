import FormalConjectures.OEIS.«255916»
import Mathlib

/-!
# Cover consecutive intervals by sums of three polygonal numbers

A set bit witnesses an actual representation. Each tile contains a small
block of signed indices with a common offset. The second mask adds ordinary
k-gonal numbers. As the j-gonal term advances, shift the result by the
difference between consecutive j-gonal numbers. The lower bits now cover
the interval up to the next j-gonal number.
-/
namespace Mixed

open OeisA255916

def signIndex (i : ℕ) : ℤ := if i%2=0 then -((i/2:ℕ):ℤ) else ((i/2:ℕ):ℤ)+1

def g (m i : ℕ) := Nat.generalizedPolygonalNumber m (signIndex i)

def delta (j i : ℕ) := (j-2)*i+1

theorem w_succ (j i : ℕ) :
    Nat.polygonalNumber j (i+1)=Nat.polygonalNumber j i+delta j i := by
  cases i with
  | zero => simp [delta]
  | succ n =>
    simp only [Nat.polygonalNumber,Nat.add_one_sub_one,delta]
    have h : (j-2)*(n+1+1)*(n+1)=(j-2)*(n+1)*n+2*((j-2)*(n+1)) := by ring
    rw [h];omega

theorem w_mono (j : ℕ) : Monotone (Nat.polygonalNumber j) :=
  monotone_nat_of_le_succ (fun i => by rw [w_succ];omega)

theorem band {m j k b skip count blocks shifts d : ℕ} :
    let f := g m
    let w := Nat.polygonalNumber j
    let pen := Nat.polygonalNumber k
    let width := delta j
    let low := fun r : ℕ => (1 <<< r) - 1
    let tile := fun a : ℕ => (Nat.rec 0 (fun r t =>
      if f a ≤ f (a+r) then t ||| (1 <<< (f (a+r)-f a)) else t) : ℕ → ℕ)
    let T : ℕ → ℕ := Nat.rec 0 (fun r t =>
      let a := r*64
      t ||| (tile a 64 <<< f a))
    let P : ℕ → ℕ := Nat.rec (T blocks) (fun r t => t ||| (T blocks <<< pen (r+1)))
    let A := P shifts &&& low d
    let B : ℕ → ℕ := Nat.rec A (fun r t => A ||| (t >>> width (b+r)))
    let ok : ℕ → Bool := Nat.rec true (fun r h =>
      let v := low (width (b+r))
      (decide (r<skip) || (v &&& B r) == v) && h)
    ok count → ∀ n : ℕ, w (b+skip)≤n → n<w (b+count) →
      IsSumOfGmPjPk m n j k := by
  intro f w pen width low tile T P A B ok
  let hit := fun n y : ℕ => ∃ t z, f t+w y+pen z=n
  have tiles (a l n : ℕ) (h : (tile a l).testBit n) : ∃ t, f t=f a+n := by
    induction l with
    | zero => exact False.elim (by simpa using (show Nat.testBit 0 n=true from h))
    | succ l ih =>
      rw [show tile a (l+1)=if f a ≤ f (a+l) then tile a l ||| (1 <<< (f (a+l)-f a))
        else tile a l from rfl] at h
      split at h
      · rw [Nat.testBit_or,Bool.or_eq_true] at h
        rcases h with h|h
        · exact ih h
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
          Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        exact ⟨a+l,by omega⟩
      exact ih h
  have ts (l n : ℕ) (h : (T l).testBit n) : ∃ t, f t=n := by
    induction l with
    | zero => exact False.elim (by simpa using (show Nat.testBit 0 n=true from h))
    | succ l ih =>
      rw [show T (l+1)=T l ||| (tile (l*64) 64 <<< f (l*64)) from rfl,
        Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨t,ht⟩ := tiles (l*64) 64 (n-f (l*64)) h.2
      exact ⟨t,by omega⟩
  have ps (l n : ℕ) (h : (P l).testBit n) : ∃ t z, f t+pen z=n := by
    induction l with
    | zero =>
      obtain ⟨t,ht⟩ := ts blocks n h
      exact ⟨t,0,by simpa [pen] using ht⟩
    | succ l ih =>
      rw [show P (l+1)=P l ||| (T blocks <<< pen (l+1)) from rfl,
        Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨t,ht⟩ := ts _ _ h.2
        exact ⟨t,l+1,by omega⟩
  have pa {n : ℕ} (h : A.testBit n) (y : ℕ) : hit (w y+n) y := by
    rw [show A=P shifts &&& low d from rfl,Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨t,z,he⟩ := ps shifts n h.1
    exact ⟨t,z,by omega⟩
  have jump (y n : ℕ) : w y+(width y+n)=w (y+1)+n := by
    rw [show w (y+1) = w y + width y from w_succ j y,add_assoc]
  have pb {l n : ℕ} (h : (B l).testBit n) : ∃ y ≤ b+l, hit (w (b+l)+n) y := by
    induction l generalizing n with
    | zero => exact ⟨b,le_rfl,pa h b⟩
    | succ l ih =>
      rw [show B (l+1)=A ||| (B l >>> width (b+l)) from rfl,
        Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
      rcases h with h|h
      · exact ⟨_,le_rfl,pa h _⟩
      · obtain ⟨y,hy,e⟩ := ih h
        rw [jump] at e
        exact ⟨y,by omega,e⟩
  have mono : Monotone w := w_mono j
  intro hc
  induction count with
  | zero =>
    intro n hn he
    have := (mono (show b+0≤b+skip by omega))
    omega
  | succ i ih =>
    rw [show ok (i+1)=((decide (i<skip) ||
        (low (width (b+i)) &&& B i) == low (width (b+i))) && ok i)
        from rfl,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    intro n hn he
    by_cases hi : n<w (b+i)
    · exact ih hc.2 n hn hi
    have hk : ¬i<skip := by
      intro g
      have := (mono (show b+(i+1)≤b+skip by omega))
      omega
    let r := n-w (b+i)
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
    rw [show n=w (b+i)+r by unfold r;omega]
    obtain ⟨y,_,t,z,h⟩ := pb eq
    exact ⟨signIndex t,y,z,h⟩

theorem glue {m j k a b c : ℕ}
    (left : ∀ n : ℕ, a≤n → n<b → IsSumOfGmPjPk m n j k)
    (right : ∀ n : ℕ, b≤n → n<c → IsSumOfGmPjPk m n j k) :
    ∀ n : ℕ, a≤n → n<c → IsSumOfGmPjPk m n j k := by
  intro n hn hc
  rcases lt_or_ge n b with h|h
  · exact left n hn h
  exact right n h hc

end Mixed
