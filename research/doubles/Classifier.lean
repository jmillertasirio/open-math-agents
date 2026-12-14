import Translate
import RTag

/-!
# Arithmetic tests for the mixed (6,7) row

Reduce each input to one of finitely many Boolean patterns. The five
pairs involving 7 are written together to make the hypotheses
in the ramified case easy to inspect.
-/

namespace Coupled

def FirstTest (n : ℕ) : Prop :=
  Hit 7 n ∨ Hit 11 n ∨ Hit 13 n ∨ Hit 17 n ∨ Hit 19 n ∨ Hit 23 n ∨ Hit 31 n

def PairTest (n : ℕ) : Prop :=
  (Hit 7 n ∧ (Hit 11 n ∨ Hit 13 n ∨ Hit 17 n ∨ Hit 19 n ∨ Hit 23 n)) ∨
  (Hit 11 n ∧ (Hit 13 n ∨ Hit 17 n ∨ Hit 19 n)) ∨
  (Hit 13 n ∧ (Hit 17 n ∨ Hit 19 n)) ∨
  (Hit 17 n ∧ Hit 19 n)

def Condition (n : ℕ) : Prop :=
  (n%3=2 ∧ FirstTest n) ∨ ((n%9=4 ∨ n%9=7) ∧ PairTest n)

theorem at_three {n : ℕ} (e : n%3=2) : Hit 3 n := by
  norm_num [Hit,m]
  exact ⟨by omega,1,by norm_num; omega⟩

theorem ramified {n : ℕ} (e : n%9=4 ∨ n%9=7) : Ram.Once n := by
  unfold Ram.Once m
  omega

namespace Count

def raw (p a : ℕ) : Bool :=
  decide (¬(p:ℤ) ∣ m a) &&
    (List.range p).any (fun i => decide ((p:ℤ) ∣ (i:ℤ)^2+5*m a))

def test (p n : ℕ) := raw p (n%p)

theorem raw_iff {p : ℕ} (hp : 0<p) (n : ℕ) : raw p n ↔ Hit p n := by
  simp only [Hit,raw,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,_,e⟩
    exact ⟨a,e⟩
  · rintro ⟨a,dv⟩
    have h : (0:ℤ)<p := by omega
    have lo := Int.emod_nonneg a h.ne'
    have hi := Int.emod_lt_of_pos a h
    refine ⟨(a%p).toNat,by omega,?_⟩
    rw [Int.toNat_of_nonneg lo]
    apply Int.dvd_of_emod_eq_zero
    rw [← Int.emod_eq_zero_of_dvd dv]
    exact ((Int.mod_modEq a (p:ℤ)).pow 2).add_right _

theorem test_iff {p : ℕ} (hp : 0<p) (n : ℕ) : test p n ↔ Hit p n := by
  rw [test,raw_iff hp]
  have e : m (n%p) ≡ m n [ZMOD (p:ℤ)] := by
    unfold m
    rw [Int.natCast_emod]
    exact ((Int.mod_modEq (n:ℤ) p).mul_left 40).add_right 23
  simp only [Hit,Int.dvd_iff_emod_eq_zero]
  have t (b : ℤ) : (b^2+5*m (n%p))%p=(b^2+5*m n)%p :=
    (e.mul_left 5).add_left _
  rw [show m (n%p)%p=m n%p from e]
  simp_rw [t]

def primes : List ℕ := [7,11,13,17,19,23,31]

def signals (L : List ℕ) (n : ℕ) := L.map (fun p => test p n)

def positive : List Bool → Bool
  | [a,b,c,d,e,f,g] => a || b || c || d || e || f || g
  | _ => false

def pair : List Bool → Bool
  | [a,b,c,d,e,f,_] =>
    (a && (b || c || d || e || f)) || (b && (c || d || e)) || (c && (d || e)) || (d && e)
  | _ => false

theorem matches_first (n : ℕ) : positive (signals primes n) ↔ FirstTest n := by
  simp only [signals,primes,List.map_cons,List.map_nil,positive,Bool.or_eq_true,
    test_iff (p:=7) (by decide),test_iff (p:=11) (by decide),
    test_iff (p:=13) (by decide),test_iff (p:=17) (by decide),
    test_iff (p:=19) (by decide),test_iff (p:=23) (by decide),
    test_iff (p:=31) (by decide),FirstTest,or_assoc]

theorem matches_pair (n : ℕ) : pair (signals primes n) ↔ PairTest n := by
  simp only [signals,primes,List.map_cons,List.map_nil,pair,Bool.or_eq_true,Bool.and_eq_true,
    test_iff (p:=7) (by decide),test_iff (p:=11) (by decide),
    test_iff (p:=13) (by decide),test_iff (p:=17) (by decide),
    test_iff (p:=19) (by decide),test_iff (p:=23) (by decide),PairTest,or_assoc]

end Count

end Coupled
