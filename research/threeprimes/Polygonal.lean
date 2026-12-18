import Roots

namespace ThreePrimes

open OMA.S_oeis_a373634

/-- Finiteness component of Somu and Tran's Conjecture 13. -/
def FiniteExceptions (s : ℕ) : Prop :=
  ∃ T, ∀ n ≥ T, ∃ y k : ℕ, IsPractical y ∧ n = y+k*((s-2)*k-(s-4))/2

def Laws := ∀ s : Triple, LocalLaw s.base

theorem apply_index {s : ℕ} {f : Curve} (j : ℕ → ℕ)
    (hj : ∀ k, (j k)*((s-2)*j k-(s-4))/2 = f.val k)
    (h : ∃ T, ∀ n ≥ T, f.represented n) : FiniteExceptions s := by
  obtain ⟨T,hT⟩ := h
  refine ⟨T,?_⟩
  intro n hn
  obtain ⟨y,k,hy,he⟩ := hT n hn
  exact ⟨y,j k,hy,by rw [hj,he]⟩

theorem odd_sides (law : Laws) {b p q : ℕ}
    (hb : 3 ≤ b) (odd : Odd b) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hd : p*q ∣ b) : FiniteExceptions (b+2) := by
  let f : Curve := ⟨2*b,b-2,by omega⟩
  have hc : Nat.Coprime 2 b := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by intro h; obtain ⟨i,hi⟩ := odd; omega)
  have hu := hc.of_dvd_right hd
  let t : Triple := ⟨2,p,q,Nat.prime_two,hp,hq,hu.of_dvd_right (dvd_mul_right _ _),
    hu.of_dvd_right (dvd_mul_left _ _),(Nat.coprime_primes hp hq).mpr hne⟩
  have ha : t.base ∣ f.A := by
    change 2*p*q ∣ 2*b
    rw [mul_assoc]
    exact Nat.mul_dvd_mul_left 2 hd
  have hc' : t.base.Coprime f.B := by
    have ht : Nat.Coprime 2 (b-2) := (Nat.coprime_sub_self_right (by omega)).mpr hc
    have hu' : Nat.Coprime b (b-2) := by
      rw [show b = b-2+2 by omega, Nat.add_sub_cancel]
      simpa using ht
    exact (ht.mul_left hu').of_dvd_left ha
  apply apply_index (f := f) (fun k => 2*k) _ (binary_tail (law t) rfl ha hc')
  intro k
  change 2*k*((b+2-2)*(2*k)-(b+2-4))/2 = k*(2*b*k-(b-2))
  rw [show b+2-4 = b-2 by omega,Nat.add_sub_cancel,← mul_assoc b,mul_comm b 2,
      mul_assoc 2 k, Nat.mul_div_cancel_left _ (by decide)]

theorem even_index {a : ℕ} (ha : 1 ≤ a) :
    ∀ k : ℕ, k*((2*a+2-2)*k-(2*a+2-4))/2 = k*(a*k-(a-1)) := by
  intro k
  rw [Nat.add_sub_cancel,show 2*a+2-4 = 2*(a-1) by omega,
    mul_assoc,← Nat.mul_sub_left_distrib,mul_left_comm,Nat.mul_div_cancel_left _ (by decide)]

theorem prev_coprime {a : ℕ} (ha : 1 ≤ a) : Nat.Coprime a (a-1) := by
  rw [show a = a-1+1 by omega,Nat.add_sub_cancel]
  simp

theorem even_sides (law : Laws) {a p q : ℕ} (ha : 1 ≤ a)
    (hp : p.Prime) (hq : q.Prime) (hp' : 2 ≠ p) (hq' : 2 ≠ q)
    (hne : p ≠ q) (hd : 2*p*q ∣ a) : FiniteExceptions (2*a+2) := by
  let f : Curve := ⟨a,a-1,by omega⟩
  let t : Triple := ⟨2,p,q,Nat.prime_two,hp,hq,
    (Nat.coprime_primes Nat.prime_two hp).mpr hp',
    (Nat.coprime_primes Nat.prime_two hq).mpr hq',(Nat.coprime_primes hp hq).mpr hne⟩
  exact apply_index (f := f) id (even_index ha)
    (binary_tail (law t) rfl hd ((prev_coprime ha).of_dvd_left hd))

theorem triple_odd (law : Laws) {a p q : ℕ} (ha : 1 ≤ a) (odd : Odd a)
    (hp : p.Prime) (hq : q.Prime) (hp' : 3 ≠ p) (hq' : 3 ≠ q)
    (hne : p ≠ q) (hd : 3*p*q ∣ a) : FiniteExceptions (2*a+2) := by
  let f : Curve := ⟨a,a-1,by omega⟩
  let t : Triple := ⟨3,p,q,Nat.prime_three,hp,hq,
    (Nat.coprime_primes Nat.prime_three hp).mpr hp',
    (Nat.coprime_primes Nat.prime_three hq).mpr hq',(Nat.coprime_primes hp hq).mpr hne⟩
  have hc : Nat.Coprime 2 a := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by intro h; obtain ⟨i,hi⟩ := odd; omega)
  exact apply_index (f := f) id (even_index ha)
    (ternary_tail (law t) rfl hd (hc.of_dvd_right hd) (Nat.sub_add_cancel ha))

end ThreePrimes
