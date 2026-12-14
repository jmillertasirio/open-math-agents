import T11End
import T31End
import T41End
import T43End
import T53End
import T59End
import T61End
import T67End
import T71End
import T73End
import T79End
import T89End
import T97End
import T103End
import T113End
import T127End
import T131End
import T137End
import T139End
import T149End
import T151End
import T157End
import T163End
import T167End
import T173End
import T179End
import T181End
import T191End
import T193End
import T197End
import T199End

/-!
# Consequences of the prime tests for the parity equation

The input d need not be squarefree. The last argument shows how
the one residual family suffices for all positive index shifts.
The separate signs and congruences in the second hypothesis of
the original reduction remain a different problem.
-/

namespace Oct.Shift

def primes : List ℕ :=
  [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199]

theorem interval : primes = ((List.range 200).filter
    (fun p => decide (11≤p ∧ p.Prime))) := by decide +kernel

theorem size : primes.length=42 := by decide

def Covered :=
  ∀ {d : ℕ}, Eligible d → ∀ p ∈ primes, Root p d → Equation d

theorem eligible_at (n : ℕ) : Eligible (210*n+211) := by
  refine ⟨by omega,1,?_⟩
  rw [one_pow,one_mul]
  show (210*n+211)%210=1%210
  omega

theorem lower {m k d : ℕ} (a : Eligible m) (e : k^2*d=m) (ne : d≠1) :
    Eligible d := by
  obtain ⟨x,h⟩ := a.2
  exact ⟨ne,x*k,by rw [mul_pow,mul_assoc,e]; exact h⟩

theorem enlarge {m k d : ℕ} (a : Eligible m) (e : k^2*d=m) (z : Equation d) :
    Equation m := by
  have o := (OMA.R_OeisA255916_conjecture_1_R1_H1_R2_H1_R1.Heptagonal.residues
    a.2.choose_spec).1.units.1
  have odd : (k:ℤ)%2=1 := by
    by_contra fail
    have ev : (2:ℤ)∣k := Int.dvd_of_emod_eq_zero (by omega)
    have w : (k:ℤ)^2*d=m := by exact_mod_cast e
    have l : (2:ℤ) ∣ m := w ▸ dvd_mul_of_dvd_left (dvd_pow ev (by decide)) _
    omega
  obtain ⟨x,y,t,h,r⟩ := z
  refine ⟨x*k,y*k,t*k,?_,?_⟩
  · rw [←e]
    push_cast
    linear_combination (k:ℤ)^2*h
  rw [Int.mul_emod,r,odd]
  decide

def Residual : Prop :=
  ∀ d : ℕ, Squarefree d → 210000000000<d → Eligible d →
    (∀ p ∈ primes, ¬ Root p d) → Equation d

theorem on_divisor (all : Covered) {k d m : ℕ} (a : Eligible m) (e : k^2*d=m)
    (h : d≤210000000000 ∨ ∃ p ∈ primes, Root p d) : Equation m := by
  by_cases u : d=1
  · apply Lattice.square_case a k
    rw [←e,u,mul_one]
    push_cast
    rfl
  have q := lower a e u
  apply enlarge a e
  rcases h with h|⟨p,v,h⟩
  · exact small q h
  exact all q p v h

theorem reduce (all : Covered) : Residual ↔ ∀ d, Eligible d → Equation d := by
  constructor
  · intro r m a
    obtain ⟨d,k,e,h⟩ := Nat.sq_mul_squarefree m
    by_cases t : d≤210000000000 ∨ ∃ p ∈ primes, Root p d
    · exact on_divisor all a e t
    push Not at t
    exact enlarge a e (r d h t.1 (lower a e (by omega)) t.2)
  exact fun h d _ _ a _ => h d a

theorem at_index {n : ℕ} (a : Equation (210*n+211)) :
    ∃ u v w : ℤ, 21*u^2+280*v^2+15*w^2=840*(n:ℤ)+844 ∧ u%2=1 := by
  obtain ⟨x,y,z,e,h⟩ := a
  push_cast at e
  exact ⟨x,y,z,by linear_combination e,h⟩

theorem on_tail (all : Covered) (tail : Residual) :
    OMA.R_OeisA255916_conjecture_1_R1.H1 :=
  fun n => at_index ((reduce all).mp tail _ (eligible_at n))

theorem sun (all : Covered) (tail : Residual)
    (signs : OMA.R_OeisA255916_conjecture_1_R1.H2) :
    ∀ n : ℕ, 0 < OeisA255916.a n :=
  OMA.R_OeisA255916_conjecture_1_R1.main (on_tail all tail) signs

theorem checked : Covered := by
  intro d h p hp s
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Lattice.P11.resolves h s
  · exact oldPrime (p:=13) (by decide) h s
  · exact oldPrime (p:=17) (by decide) h s
  · exact oldPrime (p:=19) (by decide) h s
  · exact oldPrime (p:=23) (by decide) h s
  · exact oldPrime (p:=29) (by decide) h s
  · exact Lattice.P31.resolves h s
  · exact oldPrime (p:=37) (by decide) h s
  · exact Lattice.P41.resolves h s
  · exact Lattice.P43.resolves h s
  · exact oldPrime (p:=47) (by decide) h s
  · exact Lattice.P53.resolves h s
  · exact Lattice.P59.resolves h s
  · exact Lattice.P61.resolves h s
  · exact Lattice.P67.resolves h s
  · exact Lattice.P71.resolves h s
  · exact Lattice.P73.resolves h s
  · exact Lattice.P79.resolves h s
  · exact oldPrime (p:=83) (by decide) h s
  · exact Lattice.P89.resolves h s
  · exact Lattice.P97.resolves h s
  · exact oldPrime (p:=101) (by decide) h s
  · exact Lattice.P103.resolves h s
  · exact oldPrime (p:=107) (by decide) h s
  · exact oldPrime (p:=109) (by decide) h s
  · exact Lattice.P113.resolves h s
  · exact Lattice.P127.resolves h s
  · exact Lattice.P131.resolves h s
  · exact Lattice.P137.resolves h s
  · exact Lattice.P139.resolves h s
  · exact Lattice.P149.resolves h s
  · exact Lattice.P151.resolves h s
  · exact Lattice.P157.resolves h s
  · exact Lattice.P163.resolves h s
  · exact Lattice.P167.resolves h s
  · exact Lattice.P173.resolves h s
  · exact Lattice.P179.resolves h s
  · exact Lattice.P181.resolves h s
  · exact Lattice.P191.resolves h s
  · exact Lattice.P193.resolves h s
  · exact Lattice.P197.resolves h s
  · exact Lattice.P199.resolves h s

theorem parity_unless : Residual → OMA.R_OeisA255916_conjecture_1_R1.H1 :=
  on_tail checked

theorem parity_at {n : ℕ} (a : ∃ p ∈ primes, Root p (210*n+211)) :
    ∃ u v w : ℤ, 21*u^2+280*v^2+15*w^2=840*(n:ℤ)+844 ∧ u%2=1 := by
  obtain ⟨p,h,s⟩ := a
  exact at_index (checked (eligible_at n) p h s)

end Oct.Shift
