import Bridge

/-!
# A simultaneous congruence check on a long interval

A missing bit has a verified square root. The first five moduli
select arithmetic progressions. For the other moduli, repeated
doubling checks every position on a progression in one bit vector.
-/

namespace Oct.Shift.Sweep

def mods : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199]

def Gap (d : ℕ) : Prop :=
  ∀ p ∈ mods, ∀ x : ℕ, 0<x → x<p → (x^2+2*d)%p≠0

theorem no_hit {d : ℕ} (h : ∀ p ∈ mods, ¬ Root p d) : Gap d := by
  intro p hp x hx lt he
  have ne : (x:ZMod p)≠0 :=
    fun eq => (Nat.not_le.mpr lt)
      (Nat.le_of_dvd hx ((ZMod.natCast_eq_zero_iff x p).mp eq))
  have e := (ZMod.natCast_eq_zero_iff (x^2+2*d) p).mpr (Nat.dvd_of_mod_eq_zero he)
  push_cast at e
  apply h p hp
  refine ⟨x,ne,?_⟩
  push_cast
  linear_combination e

theorem no_root {d : ℕ} (h : Gap d) (p : ℕ) (l : p ∈ mods) : ¬Root p d := by
  have hp : 0<p := by
    have table : mods.all (fun i => decide (0 < i)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp table p l)
  let _ : NeZero p := ⟨hp.ne'⟩
  rintro ⟨x,nx,e⟩
  apply h p l x.val (Nat.pos_of_ne_zero ((ZMod.val_ne_zero x).mpr nx)) (ZMod.val_lt x)
  apply Nat.mod_eq_zero_of_dvd
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  push_cast at *
  rw [ZMod.natCast_zmod_val]
  linear_combination e

structure Row where
  p : ℕ
  inv : ℕ
  k : ℕ
  b : ℕ
  roots : ℕ

def safe (s : ℕ) (r : Row) : Bool :=
  decide (0<r.p) && mods.contains r.p &&
    (List.range r.p).all (fun j =>
      let x := (r.roots >>> (8*j))%256
      r.b.testBit j ||
        (decide (0<x) && decide (x<r.p) && decide ((x^2+2*(s*j))%r.p=0)))

theorem marked {s d j : ℕ} {r : Row} (h : Gap d) (u : safe s r)
    (lt : j<r.p) (e : s*j ≡ d [MOD r.p]) : r.b.testBit j := by
  simp only [safe,Bool.and_eq_true,List.contains_iff_mem] at u
  have ok := List.all_eq_true.mp u.2 j (List.mem_range.mpr lt)
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with a|⟨⟨a,b⟩,c⟩
  · exact a
  exfalso
  apply h r.p u.1.2 _ a b
  exact ((e.mul_left 2).add_left _).symm.trans (show _ ≡ 0 [MOD r.p] by
    rw [Nat.ModEq,c,Nat.zero_mod])

def step : ℕ := 223092870
def width : ℕ := 1048576
def limit : ℕ := 233929829253120

def tile (p b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 => let w := tile p b k; w ||| (w <<< (p*2^k))

theorem tile_bit {p b k t : ℕ} (lt : t<p*2^k) (hb : b.testBit (t%p)) :
    (tile p b k).testBit t := by
  induction k generalizing t with
  | zero =>
    rw [pow_zero,mul_one] at lt
    rwa [tile,← Nat.mod_eq_of_lt lt]
  | succ k ih =>
    rw [tile,Nat.testBit_or,Bool.or_eq_true]
    by_cases u : t<p*2^k
    · exact Or.inl (ih u hb)
    right
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    rw [pow_succ,←mul_assoc] at lt
    refine ⟨by omega,ih (by omega) ?_⟩
    have eq : (t-p*2^k)%p=t%p := by
      calc
        _ = (t-p*2^k+p*2^k)%p := (Nat.add_mul_mod_self_left _ _ _).symm
        _ = t%p := by rw [Nat.sub_add_cancel (by omega)]
    rwa [eq]

def broad (r : Row) : Bool :=
  safe step r && decide ((step*r.inv)%r.p=1%r.p) && decide (r.p+width≤r.p*2^r.k)

def read (r : Row) (a : ℕ) : ℕ :=
  tile r.p r.b r.k >>> (a*r.inv%r.p)

theorem read_bit {a t d : ℕ} {r : Row} (h : Gap d) (eq : a+step*t=d)
    (lt : t<width) (ok : broad r) : (read r a).testBit t := by
  simp only [broad,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨safe',inv⟩,large⟩ := ok
  have hp : 0<r.p := by
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at safe'
    exact safe'.1.1
  rw [read,Nat.testBit_shiftRight]
  apply tile_bit
  · have u := Nat.mod_lt (a*r.inv) hp
    omega
  apply marked h safe' (Nat.mod_lt _ hp)
  have i : step*r.inv ≡ 1 [MOD r.p] := inv
  calc
    _ ≡ step*(a*r.inv%r.p+t) [MOD r.p] := (Nat.mod_modEq _ _).mul_left _
    _ ≡ step*(a*r.inv+t) [MOD r.p] := ((Nat.mod_modEq _ _).add_right t).mul_left _
    _ = (step*r.inv)*a+step*t := by ring
    _ ≡ 1*a+step*t [MOD r.p] := (i.mul_right a).add_right _
    _ = d := by rw [one_mul,eq]

def residual (L : List Row) (a : ℕ) :=
  L.foldl (fun x r => x &&& read r a) (2^width-1)

theorem remain {d t a : ℕ} {L : List Row} (h : Gap d) (eq : a+step*t=d) (lt : t<width)
    (safe' : L.all broad) : (residual L a).testBit t := by
  suffices hs : ∀ x : ℕ, x.testBit t →
      (L.foldl (fun v r => v &&& read r a) x).testBit t by
    exact hs _ (by rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; exact lt)
  induction L with
  | nil => exact fun _ h => h
  | cons r L ih =>
    rw [List.all_cons,Bool.and_eq_true] at safe'
    intro x hx
    rw [List.foldl_cons]
    apply ih safe'.2
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨hx,read_bit h eq lt safe'.1⟩

def run : List Row → ℕ → ℕ → List ℕ
  | [], _, a => [a]
  | r::L, s, a => (List.range r.p).flatMap fun i =>
      let b := a+s*i
      if r.b.testBit (b%r.p) then run L (s*r.p) b else []

def stride : List Row → ℕ → ℕ
  | [], s => s
  | r::L,s => stride L (s*r.p)

theorem run_mem {d s a t : ℕ} {L : List Row} (h : Gap d) (e : a+s*t=d)
    (ok : L.all (safe 1)) : ∃ b ∈ run L s a, ∃ u, b+stride L s*u=d := by
  induction L generalizing s a t with
  | nil => exact ⟨a,List.mem_singleton_self _,t,e⟩
  | cons r L ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have hp : 0<r.p := by
      have f := ok.1
      simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at f
      exact f.1.1
    let b := a+s*(t%r.p)
    have eq : b+s*r.p*(t/r.p)=d := by
      rw [←e]
      unfold b
      calc
        _ = a+s*(t%r.p+r.p*(t/r.p)) := by ring
        _ = a+s*t := by rw [Nat.mod_add_div]
    have i : r.b.testBit (b%r.p) := by
      apply marked h ok.1 (Nat.mod_lt _ hp)
      rw [one_mul,←eq,show s*r.p*(t/r.p)=r.p*(s*(t/r.p)) by ring]
      exact (Nat.mod_modEq b r.p).trans (Nat.ModEq.symm (Nat.add_mul_mod_self_left _ _ _))
    obtain ⟨c,l,v,z⟩ := ih eq ok.2
    refine ⟨c,?_,v,z⟩
    rw [run]
    apply List.mem_flatMap.mpr
    refine ⟨t%r.p,List.mem_range.mpr (Nat.mod_lt _ hp),?_⟩
    change c ∈ if r.b.testBit (b%r.p) then run L (s*r.p) b else []
    rwa [if_pos i]

end Oct.Shift.Sweep
