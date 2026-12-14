import MapsSix

/-!
# Checking the sign certificates for the hexagonal row

There are four residue tags. Each record starts with a five-bit
length, then the matrices and one bit per clause for which of the
two heptagonal coordinates is being used. A sign tree follows.
-/

namespace Lifts.Six

structure Record where
  r : ℕ
  data : ℕ

def read (p r : ℕ) : ℕ → ℕ → List M → Bool
  | 0, data, L => decide (choosePair L [] 32 data = some 0)
  | k+1, data, L =>
    let A := readM (data >>> 1)
    legal p r A && read p r k (data >>> 145) (clause A (data%2)::L)

def sane (p : ℕ) (u : Record) : Bool :=
  read p u.r (u.data%32) (u.data >>> 5) []

def certified (p : ℕ) (L : List Record) : Bool :=
  L.all (sane p) && (List.range 4).all fun i => L.any (fun e => decide (i=e.r))

theorem read_false {n p r k data : ℕ} {t : V} {L : List M} (s : Seed n p t)
    (h : At p t r) (fail : ¬Goal n) (ok : read p r k data L=true)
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
    · exact inequality s h fail ok.1 _
    · exact w _ g

theorem restore {n p : ℕ} {L : List Record} (div : p^2 ∣ 40*n+23)
    (ok : certified p L=true) : Goal n := by
  obtain ⟨t,s⟩ := initial div
  obtain ⟨k,hk,h⟩ := locate s
  simp only [certified,Bool.and_eq_true] at ok
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp (all_get ok.2 hk)
  rw [of_decide_eq_true e] at h
  by_contra fail
  exact read_false s h fail (all_get ok.1 hr) (by simp)

structure Entry where
  p : ℕ
  records : List Record

def ok (E : Entry) : Bool :=
  certified E.p E.records

def covers (L : List Entry) : Bool :=
  (List.range 1001).all fun a =>
    if (a=11 ∨ 17≤a) ∧ a.Coprime 40 then L.any (fun e => decide (a%e.p=0)) else true

theorem criterion {n a : ℕ} {L : List Entry} (okAll : L.all ok=true)
    (cov : covers L=true) (lo : a=11 ∨ 17≤a) (hi : a≤1000) (div : a^2 ∣ 40*n+23) :
    Goal n := by
  have cop : (40*n+23).Coprime 40 := by
    rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,
      show (40*n+23)%40=23 by omega]
    decide
  have cp : a.Coprime 40 :=
    Nat.Coprime.of_dvd_left ((dvd_pow_self a (by decide : 2≠0)).trans div) cop
  have h := List.all_eq_true.mp cov a (List.mem_range.mpr (by omega))
  simp only [if_pos (And.intro lo cp)] at h
  obtain ⟨e,u,v⟩ := List.any_eq_true.mp h
  have w := all_get okAll u
  have d : e.p ∣ a := Nat.dvd_of_mod_eq_zero (of_decide_eq_true v)
  exact restore ((pow_dvd_pow_of_dvd d 2).trans div) w

theorem split_all {α : Type} {f : α → Bool} {L : List α} (k : ℕ)
    (a : (L.take k).all f=true) (b : (L.drop k).all f=true) : L.all f=true := by
  rw [← List.take_append_drop k L,List.all_append,a,b];rfl

end Lifts.Six
