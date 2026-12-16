import Exchange

open OMA.S_oeis_a222603

namespace PracticalTree

namespace Branching

/-- The four desired offsets have linear factorizations around m.
Three of them use the exchange of a small factor. -/
def target (m : ℕ) : ℕ := (m-1)*(5*m-2)

structure Residues (m : ℕ) : Prop where
  a : m%128 = 105
  b : m%832 = 809
  c : m%8 = 1
  d : m%12 = 9
  e : m%72 = 9
  f : m%252 = 81

lemma at_zero {m : ℕ} (big : 30 ≤ m) (res : Residues m)
    (pr : IsPractical (2*(m-1))) : IsPractical (target m) := by
  let r := (m-1)/8
  have ma := res.a
  have mb := res.b
  have eq : m-1 = 8*r := by unfold r; omega
  have old : IsPractical (16*r) := by rwa [show 16*r = 2*(m-1) by omega]
  have base : IsPractical 104 := Cert.practical
    (show Cert.valid 104 [(2,3),(13,1)] by decide)
  have ca : Nat.Coprime 16 r := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,show r%16=13 by unfold r; omega]
    decide
  have cb : Nat.Coprime 104 r := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,show r%104=101 by unfold r; omega]
    decide
  have start := exchange old base ca cb (by decide +kernel)
  let u := (5*m-2)/13
  have et : 5*m-2 = 13*u := by unfold u; omega
  have top : target m = 104*r*u := by rw [target,eq,et]; ring
  rw [top]
  exact Prac.practical_block start (by omega) (by omega)

lemma at_two {m : ℕ} (big : 30 ≤ m) (res : Residues m)
    (pr : IsPractical (2*m)) : IsPractical (target m-2) := by
  let u := (5*m-7)/2
  have := res.c
  have et : 5*m-7 = 2*u := by unfold u; omega
  have top : target m-2 = 2*m*u := by
    unfold target
    have f : m = (m-1)+1 := by omega
    have g : 5*m-2 = 2*u+5 := by omega
    rw [g]
    rw [show (m-1)*(2*u+5) = 2*m*u+2 by
      linarith only [congrArg (· * (2*u)) f,show 5*(m-1) = 2*u+2 by omega]]
    omega
  have sub : ({m,2*m} : Finset ℕ) ⊆ (2*m).divisors := by
    exact Finset.insert_subset
      (Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,by omega⟩)
      (Finset.singleton_subset_iff.mpr (Nat.mem_divisors_self _ (by omega)))
  have cap := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) sub
  rw [Finset.sum_pair (by omega : m ≠ 2*m)] at cap
  rw [top]
  exact Prac.practical_mul pr (by omega) (by omega)

lemma at_fourteen {m : ℕ} (big : 30 ≤ m) (res : Residues m)
    (pr : IsPractical (2*(m+1))) : IsPractical (target m-14) := by
  let r := (m+1)/2
  have ma := res.c
  have mb := res.d
  have eq : m+1 = 2*r := by unfold r; omega
  have old : IsPractical (4*r) := by rwa [show 4*r = 2*(m+1) by omega]
  have base : IsPractical 6 := Cert.practical (show Cert.valid 6 [(2,1),(3,1)] by decide)
  have ca : Nat.Coprime 4 r := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,show r%4=1 by unfold r; omega]
    decide
  have cb : Nat.Coprime 6 r := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,show r%6=5 by unfold r; omega]
    decide
  have start := exchange old base ca cb (by decide +kernel)
  let u := (5*m-12)/3
  have et : 5*m-12 = 3*u := by unfold u; omega
  have top : target m-14 = 6*r*u := by
    have g : 5*m-2 = 3*u+10 := by omega
    have f : m-1+2 = 2*r := by omega
    have h : target m = 6*r*u+14 := by
      rw [target,g]
      linarith only [congrArg (· * (3*u)) f,show 10*(m-1) = 6*u+14 by omega]
    omega
  rw [top]
  exact Prac.practical_block start (by omega) (by omega)

lemma at_twenty_six {m : ℕ} (big : 30 ≤ m) (res : Residues m)
    (pr : IsPractical (2*(m-3))) : IsPractical (target m-26) := by
  let r := (m-3)/6
  have ma := res.e
  have mb := res.f
  have eq : m-3 = 6*r := by unfold r; omega
  have old : IsPractical (12*r) := by rwa [show 12*r = 2*(m-3) by omega]
  have base : IsPractical 42 := Cert.practical (show Cert.valid 42 [(2,1),(3,1),(7,1)] by decide)
  have ca : Nat.Coprime 12 r := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,show r%12=1 by unfold r; omega]
    decide
  have cb : Nat.Coprime 42 r := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,show r%42=13 by unfold r; omega]
    decide
  have start := exchange old base ca cb (by decide +kernel)
  let u := (5*m+8)/7
  have et : 5*m+8 = 7*u := by unfold u; omega
  have top : target m-26 = 42*r*u := by
    have g : 5*m-2+10 = 7*u := by omega
    have f : m-1 = 6*r+2 := by omega
    have h : target m = 42*r*u+26 := by
      rw [target,f]
      linarith only [congrArg (6*r * ·) g,show 2*(5*m-2) = 60*r+26 by omega]
    omega
  rw [top]
  exact Prac.practical_block start (by omega) (by omega)

end Branching

end PracticalTree
