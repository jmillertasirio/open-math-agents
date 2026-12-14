import MapsEight

/-!
# Checking the sign certificates for the octagonal and nonagonal row

Each entry covers a region of modulus dividing 9. Store the number of
matrices in five bits, their denominators in four bits, and their nine
signed coefficients in 16 bits each. The remaining data is the tree.
-/

namespace Lifts.Eight

structure Record where
  r : Region
  data : ℕ

def read (p : ℕ) (r : Region) : ℕ → ℕ → List M → Bool
  | 0, data, L => decide (choosePair L [] 32 data = some 0)
  | k+1, data, L =>
    let A := readM (data >>> 4)
    legal p r (↑(data%16 : ℕ)) A && read p r k (data >>> 148) (A::L)

def sane (p : ℕ) (u : Record) : Bool :=
  read p u.r (u.data%32) (u.data >>> 5) []

def includes (i j k : ℕ) (u : Record) : Bool :=
  decide ((9:ℤ)%u.r.q=0) && decide (u.r.k=(k:ℤ)) &&
    decide (((i:ℤ)-u.r.i)%u.r.q=0) && decide (((j:ℤ)-u.r.j)%u.r.q=0)

def certified (p : ℕ) (L : List Record) : Bool :=
  L.all (sane p) &&
  [0,1].all fun k => (List.range 9).all fun i => (List.range 9).all fun j =>
    L.any (includes i j k)

theorem read_false {n p k data : ℕ} {t : V} {r : Region} {L : List M} (s : Seed n p t)
    (h : At t r) (fail : ¬Goal n) (ok : read p r k data L=true)
    (w : ∀ A ∈ L, PairAt t A) : False := by
  induction k generalizing data L with
  | zero =>
    simp only [read,decide_eq_true_eq] at ok
    exact rejects w ok
  | succ k ih =>
    simp only [read,Bool.and_eq_true] at ok
    apply ih ok.2
    intro A ha
    rcases List.mem_cons.mp ha with rfl|g
    · exact inequality s h fail ok.1
    · exact w _ g

theorem normalize {t : V} {n p : ℕ} (s : Seed n p t) (x : ℤ) :
    ∃ i ∈ List.range 9, (9:ℤ) ∣ x-(i:ℤ)*t.z := by
  have pr : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have n : ¬3 ∣ t.z := by
    intro l
    have := dvd_mul_of_dvd_right l (p:ℤ)
    have := s.third
    omega
  have cp : IsCoprime t.z 9 := by
    rw [show (9:ℤ)=3^2 by decide]
    exact (pr.coprime_iff_not_dvd.mpr n).symm.pow_right
  obtain ⟨a,b,h⟩ := cp
  refine ⟨(x*a%9).toNat,List.mem_range.mpr (by omega),b*x+(x*a/9)*t.z,?_⟩
  rw [Int.toNat_of_nonneg (by omega),Int.emod_def]
  linear_combination -x*h

theorem checked {n p : ℕ} {L : List Record} (div : p^2 ∣ 210*n+211)
    (big : p^2<210*n+211) (ok : certified p L=true) : Goal n := by
  obtain ⟨t,s⟩ := initial div big
  obtain ⟨i,hi,x⟩ := normalize s t.x
  obtain ⟨j,hj,y⟩ := normalize s t.y
  let k := (t.y%2).toNat
  have hk : k ∈ [0,1] := by simp only [List.mem_cons,List.not_mem_nil,or_false];dsimp [k];omega
  simp only [certified,Bool.and_eq_true] at ok
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp (all_get (all_get (all_get ok.2 hk) hi) hj)
  simp only [includes,Bool.and_eq_true,decide_eq_true_eq,← Int.dvd_iff_emod_eq_zero] at e
  have a := e.1.1.1
  have h : At t r.r := by
    constructor
    · rw [show t.x-r.r.i*t.z=t.x-i*t.z+((i:ℤ)-r.r.i)*t.z by ring]
      exact dvd_add (a.trans x) (dvd_mul_of_dvd_left e.1.2 _)
    · rw [show t.y-r.r.j*t.z=t.y-j*t.z+((j:ℤ)-r.r.j)*t.z by ring]
      exact dvd_add (a.trans y) (dvd_mul_of_dvd_left e.2 _)
    · rw [e.1.1.2]
      exact (Int.toNat_of_nonneg (by omega : 0≤t.y%2)).symm
  by_contra fail
  exact read_false s h fail (all_get ok.1 hr) (by simp)

def small (p : ℕ) (v : V) : Bool :=
  decide (p^2%210≠1) ||
    (decide (Q v=4*(p:ℤ)^2) && decide (v.y%14=5) && decide (v.z%3=1) &&
      decide (v.y≤5) && decide (v.z≤1))

theorem restore {n p : ℕ} {L : List Record} {v : V} (div : p^2 ∣ 210*n+211)
    (ok : certified p L=true) (one : small p v=true) : Goal n := by
  have a : p^2≤210*n+211 := Nat.le_of_dvd (by omega) div
  rcases a.eq_or_lt with a|a
  · simp only [small,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at one
    rcases one with z|⟨⟨⟨⟨e,y⟩,z⟩,b⟩,c⟩
    · omega
    have d : (p:ℤ)^2=m n := by unfold m;exact_mod_cast a
    rw [d] at e
    exact ⟨v,⟨e,y,z⟩,b,c⟩
  · exact checked div a ok

structure Entry where
  p : ℕ
  records : List Record
  witness : V

def ok (E : Entry) : Bool :=
  certified E.p E.records && small E.p E.witness

def covers (L : List Entry) : Bool :=
  (List.range 1001).all fun a =>
    if 29≤a ∧ a.Coprime 210 then L.any (fun e => decide (a%e.p=0)) else true

theorem criterion {n a : ℕ} {L : List Entry} (okAll : L.all ok=true)
    (cov : covers L=true) (lo : 29≤a) (hi : a≤1000) (div : a^2 ∣ 210*n+211) :
    Goal n := by
  have cop : (210*n+211).Coprime 210 := by
    rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,
      show (210*n+211)%210=1 by omega]
    decide
  have cp : a.Coprime 210 :=
    Nat.Coprime.of_dvd_left ((dvd_pow_self a (by decide : 2≠0)).trans div) cop
  have h := List.all_eq_true.mp cov a (List.mem_range.mpr (by omega))
  simp only [if_pos (And.intro lo cp)] at h
  obtain ⟨e,u,v⟩ := List.any_eq_true.mp h
  have w := all_get okAll u
  rw [ok,Bool.and_eq_true] at w
  have d : e.p ∣ a := Nat.dvd_of_mod_eq_zero (of_decide_eq_true v)
  exact restore ((pow_dvd_pow_of_dvd d 2).trans div) w.1 w.2

theorem split_all {α : Type} {f : α → Bool} {L : List α} (k : ℕ)
    (a : (L.take k).all f=true) (b : (L.drop k).all f=true) : L.all f=true := by
  rw [← List.take_append_drop k L,List.all_append,a,b];rfl

end Lifts.Eight
