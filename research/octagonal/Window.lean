import Sieve

/-!
# Sharpness of the two search windows

For a fixed outer index, a remaining sum r of a generalized
heptagonal and a j-gonal number satisfies
  40r + 9 = (10z-3)² + 40 P_j(x).
Sieve the ordinary index x by this necessary square condition.
-/

namespace Oct.Shift.Records
open Nat
open Sweep (tile tile_bit)

def mask (P : ℕ → Bool) : ℕ → ℕ :=
  Nat.rec 0 (fun i m => if P i then m ||| (1 <<< i) else m)

theorem kept {P : ℕ → Bool} {i l : ℕ} (lt : i<l) (ok : P i) :
    (mask P l).testBit i := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [show mask P (l+1)=(if P l then mask P l ||| (1 <<< l) else mask P l) from rfl]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h|rfl
    · split
      · rw [Nat.testBit_or,Bool.or_eq_true]
        exact Or.inl (ih h)
      exact ih h
    simp [ok,Nat.testBit_or,Nat.testBit_shiftLeft]

def residues (p : ℕ) : ℕ :=
  Nat.rec 0 (fun i m => m ||| (1 <<< (i^2%p))) p

theorem square {p n : ℕ} (hp : 0<p) : (residues p).testBit (n^2%p) := by
  suffices h : ∀ l : ℕ, n%p<l →
      (Nat.rec (motive:=fun _ => ℕ) 0 (fun i m => m ||| (1 <<< (i^2%p))) l).testBit (n^2%p) by
    exact h p (Nat.mod_lt _ hp)
  intro l lt
  induction l with
  | zero => omega
  | succ l ih =>
    change (_ ||| (1 <<< (l^2%p)) : ℕ).testBit (n^2%p)
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h|e
    · exact Or.inl (ih h)
    right
    have eq : (n^2)%p=(l^2)%p := (show n ≡ l [MOD p] by
      rw [←e];exact (Nat.mod_modEq n p).symm).pow 2
    simp [eq,Nat.testBit_shiftLeft]

theorem poly (j x : ℕ) :
    40*polygonalNumber j x+20*(j-2)*x=20*(j-2)*x^2+40*x := by
  cases x with
  | zero => simp [polygonalNumber]
  | succ x =>
    have even : 2 ∣ (j-2)*(x+1)*x := by
      rw [mul_assoc]
      apply dvd_mul_of_dvd_right
      rcases Nat.even_or_odd x with ⟨a,e⟩|⟨a,e⟩
      · exact dvd_mul_of_dvd_right (by omega) _
      exact dvd_mul_of_dvd_left (by omega) _
    obtain ⟨k,h⟩ := even
    simp only [polygonalNumber,Nat.add_sub_cancel,h,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    generalize (j-2)=v at *
    nlinarith only [h]

def key (p j r x : ℕ) :=
  (40*r+9+20*(j-2)*x + (p-1)*(20*(j-2)*x^2+40*x))%p

theorem match_key {p j r x n : ℕ} (hp : 0<p)
    (e : 40*r+9=n^2+40*polygonalNumber j x) :
    key p j r (x%p)=n^2%p := by
  have h := Nat.mod_modEq x p
  have f : key p j r (x%p)=key p j r x :=
    ((h.mul_left (20*(j-2))).add_left (40*r+9)).add
      ((((h.pow 2).mul_left (20*(j-2))).add (h.mul_left 40)).mul_left (p-1))
  rw [f,key,e,add_assoc (n^2) (40*polygonalNumber j x),poly]
  generalize (20*(j-2)*x^2+40*x)=q
  rw [add_assoc,show q+(p-1)*q=p*q by
    conv_rhs => rw [← Nat.sub_add_cancel (show 1≤p from hp)]
    ring,Nat.add_mul_mod_self_left]

def cols : List (ℕ × ℕ) :=
  [(3,13),(7,12),(11,11),(13,11),(17,10),(19,10),(23,10),(29,10),
   (31,10),(37,9),(41,9),(43,9),(47,9),(53,9),(59,9),(61,9),
   (67,8),(71,8),(73,8),(79,8),(83,8),(89,8),(97,8),(101,8),
   (103,8),(107,8),(109,8),(113,8)]

def window (j r : ℕ) (pair : ℕ × ℕ) :=
  let p := pair.1
  tile p (mask (fun x => (residues p).testBit (key p j r x)) p) pair.2

def intersection (w j r : ℕ) : ℕ :=
  cols.foldl (fun m c => if m=0 then 0 else m &&& window j r c) ((1 <<< w)-1)

theorem survives {j r x n w : ℕ} (bound : w≤16384) (lt : x<w)
    (e : 40*r+9=n^2+40*polygonalNumber j x) :
    (intersection w j r).testBit x := by
  have ok : cols.all (fun c => decide (0<c.1 ∧ 16384≤c.1*2^c.2)) := by decide +kernel
  unfold intersection
  suffices h : ∀ m : ℕ, m.testBit x →
      (cols.foldl (fun m c => if m=0 then 0 else m &&& window j r c) m).testBit x by
    apply h
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true lt
  generalize cols=L at *
  induction L with
  | nil => exact fun _ h => h
  | cons a L ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨pos,big⟩ := of_decide_eq_true ok.1
    intro m hit
    have nn : m≠0 := by rintro rfl;simp at hit
    rw [List.foldl_cons,if_neg nn]
    apply ih ok.2
    rw [Nat.testBit_and,Bool.and_eq_true]
    refine ⟨hit,tile_bit (by exact lt.trans_le (bound.trans big)) ?_⟩
    apply kept (Nat.mod_lt _ pos)
    rw [match_key pos e]
    exact square pos

theorem mono (k : ℕ) : Monotone (polygonalNumber k) := by
  intro x y h
  unfold polygonalNumber
  exact Nat.add_le_add (Nat.div_le_div_right
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (Nat.sub_le_sub_right h _))) h

theorem square_identity (z : ℤ) :
    40*generalizedPolygonalNumber 7 z+9=(10*z-3).natAbs^2 := by
  have h : 0≤5*z^2-3*z := by
    rcases le_or_gt z 0 with t|t
    · nlinarith only [t,sq_nonneg z]
    nlinarith only [t,mul_nonneg t.le (show 0≤5*z-3 by omega)]
  have s := OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1.Heptagonal.sqParity z
  have d : 2 ∣ 5*z^2-3*z := by omega
  have q := Int.ediv_nonneg h (by decide : (0:ℤ)≤2)
  apply Int.ofNat_inj.mp
  push_cast
  rw [sq_abs]
  unfold generalizedPolygonalNumber
  norm_num
  rw [max_eq_left q]
  linear_combination 20*(Int.mul_ediv_cancel' d)

def scan (n j k b l w : ℕ) : Bool :=
  decide (w≤16384) && decide (n < polygonalNumber k (b+l)) &&
  decide (n < polygonalNumber k b + polygonalNumber j w) &&
  (List.range l).all fun i => intersection w j (n-polygonalNumber k (b+i)) == 0

theorem exclude {n j k b l w : ℕ} (ok : scan n j k b l w)
    {z : ℤ} {x y : ℕ}
    (e : generalizedPolygonalNumber 7 z + polygonalNumber j x + polygonalNumber k y=n) :
    y < b := by
  simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨bound,high⟩,wide⟩,all⟩ := ok
  by_contra! low
  have h : y<b+l := by
    by_contra! t
    have := mono k t
    omega
  have width : x<w := by
    by_contra! t
    have := mono k low
    have := mono j t
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le low
  have v := beq_iff_eq.mp (List.all_eq_true.mp all i (List.mem_range.mpr (by omega)))
  have r : 40*(n-polygonalNumber k (b+i))+9=(10*z-3).natAbs^2+40*polygonalNumber j x := by
    have := square_identity z
    omega
  have bit := survives bound width r
  rw [v] at bit
  simp at bit

end Oct.Shift.Records
