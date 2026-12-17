import AllLifts
import Uniform

/-!
# A necessary and sufficient criterion for each index class

For any positive c, including even c, all sufficiently large n have a
representation with index r modulo 2c and a practical multiple of c
if and only if the immediate congruence P(r) = n modulo c holds.
The constructed practical summand is even a multiple of 324c.
-/
namespace PentagonalTail
namespace Factor
open OMA.S_oeis_a373421

theorem dyadic_unique {x y j : ℕ} (h : polygonal x ≡ polygonal y [MOD 2^j])
    (h₂ : x%2 = y%2) : x ≡ y [MOD 2^(j+1)] := by
  by_cases h0 : x+y=0
  · rw [show x = y by omega]
  let t := 3*(x+y)-1
  have ht : t+1 = 3*(x+y) := by unfold t; omega
  have he (u v : ℕ) (hu : t+1=3*(u+v)) :
      t*u = 2*polygonal u + 3*u*v := by
    nlinarith only [congrArg (fun z : ℕ => z*u) hu,twice_add u]
  have hc : Nat.Coprime (2^(j+1)) t := by
    apply Nat.Coprime.pow_left
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    omega
  apply Nat.ModEq.cancel_left_of_coprime hc
  rw [he x y ht,he y x (by omega),Nat.mul_right_comm 3 y x,pow_succ']
  exact (h.mul_left' 2).add_right _

theorem by_parity (n K r : ℕ) :
    ∃ Z, Supply n K Z ∧ (K+Z)%2 = r%2 := by
  obtain ⟨X,Y,hx,hy,_,hne⟩ := supplies n K
  by_cases h : (K+X)%2 = r%2
  · exact ⟨X,hx,h⟩
  · exact ⟨Y,hy,by omega⟩

theorem lift_any {n K c r : ℕ} (hc : 0 < c) (hl : c ≤ K)
    (hr : polygonal r ≡ n [MOD c]) :
    ∃ X, Roots n K (2*c) X ∧ K+X ≡ r [MOD 2*c] := by
  obtain ⟨j,t,h₂,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hc.ne' 2 (by decide)
  have ht : 0 < t := Nat.pos_of_ne_zero (fun h => h₂ (by rw [h]; exact dvd_zero _))
  have hd : t ∣ c := by rw [he]; exact dvd_mul_left _ _
  have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr h₂
  obtain ⟨Z,hz,hp⟩ := by_parity n K r
  obtain ⟨X,hx,hxt,hxz⟩ := lift_odd ht (Nat.coprime_two_left.mp hcop)
    ((Nat.le_of_dvd hc hd).trans hl) (hr.of_dvd hd) hz
  have hroot : Roots n K (2*c) X := by
    intro a b limit
    have heq : 2*c*(2^a*3^b) = t*(2^(j+1+a)*3^b) := by rw [he,pow_add,pow_succ']; ring
    rw [heq] at limit ⊢
    exact hx _ _ limit
  have hmod : polygonal (K+X) ≡ n [MOD 2*c] := by
    simpa using (hroot 0 0 (by simpa using (show 2*c ≤ 4*K by omega)))
  have hparity : (K+X)%2 = r%2 := by
    rw [← hp]
    exact (hxz.of_dvd (dvd_mul_right 2 _)).add_left K
  have hj : 2^j ∣ c := by rw [he]; exact dvd_mul_right _ _
  have hm := ((hmod.of_dvd (dvd_mul_left c _)).trans hr.symm).of_dvd hj
  refine ⟨X,hroot,?_⟩
  rw [show 2*c = 2^(j+1)*t by rw [he,pow_succ',Nat.mul_assoc]]
  exact (Nat.modEq_and_modEq_iff_modEq_mul (hcop.pow_left _)).mp
    ⟨dyadic_unique hm hparity,hxt⟩

/-- A representation with k = r modulo 2c has the required local property. -/
def InClass (n c r : ℕ) : Prop :=
  ∃ p k, IsPractical p ∧ c ∣ p ∧ p+polygonal k = n ∧ k ≡ r [MOD 2*c]

theorem InClass.necessary {n c r : ℕ} (h : InClass n c r) : polygonal r ≡ n [MOD c] := by
  obtain ⟨p,k,_,hd,rfl,hk⟩ := h
  refine (poly_mod hk).symm.trans ?_
  simpa only [Nat.zero_add] using ((Nat.modEq_zero_iff_dvd.mpr hd).symm.add_right (polygonal k))

theorem Realizes.in_class {n c r : ℕ} (h : Realizes n (2*c) r) : InClass n c r := by
  obtain ⟨p,k,hp,hd,he,hk⟩ := h
  exact ⟨p,k,hp,((dvd_mul_left c 2).trans (dvd_mul_left _ _)).trans hd,he,hk⟩

/-- Every admissible root occurs, with a practical summand divisible by 324c. -/
theorem all_residues (c : ℕ) (hc : 0 < c) :
    ∃ N, ∀ n ≥ N, ∀ r : ℕ, polygonal r ≡ n [MOD c] ↔ Realizes n (2*c) r := by
  obtain ⟨M,hM⟩ := all_lifts (2*c) (by omega)
  refine ⟨3*(M+c)^2+1,?_⟩
  intro n hn r
  refine ⟨?_,fun h => h.in_class.necessary⟩
  intro hr
  obtain ⟨K,hb⟩ := boundary_exists n (by omega)
  have hk := large_K (N:=M+c) hb (by omega)
  obtain ⟨X,hx,hxr⟩ := lift_any hc (by omega : c ≤ K) hr
  exact (hM n K X hb (by omega) hx).transfer hxr

theorem class_criterion (c : ℕ) (hc : 0 < c) :
    ∃ N, ∀ n ≥ N, ∀ r : ℕ, InClass n c r ↔ polygonal r ≡ n [MOD c] := by
  obtain ⟨N,h⟩ := all_residues c hc
  exact ⟨N,fun n hn r => ⟨InClass.necessary,fun hr => ((h n hn r).mp hr).in_class⟩⟩

theorem any_modulus (c : ℕ) (hc : 0 < c) :
    ∃ N, ∀ n ≥ N, Represents n c ↔ ∃ r, polygonal r ≡ n [MOD c] := by
  obtain ⟨N,h⟩ := class_criterion c hc
  refine ⟨N,?_⟩
  intro n hn
  constructor
  · rintro ⟨p,k,hp,hd,he⟩
    exact ⟨k, (show InClass n c k from ⟨p,k,hp,hd,he,Nat.ModEq.refl _⟩).necessary⟩
  · rintro ⟨r,hr⟩
    obtain ⟨p,k,hp,hd,he,_⟩ := (h n hn r).mpr hr
    exact ⟨p,k,hp,hd,he⟩

end Factor
end PentagonalTail
