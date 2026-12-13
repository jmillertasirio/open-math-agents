import IntervalProof

namespace CubicResidues.Interval

open OMA.S_oeis_a123365 (cubes)
open OMA.R_oeis_a123365_R1

theorem exactCount {p : ℕ} (hp : p.Prime) (res : p%3=2) (e : ℕ) :
    (p^2+p+1)*cubes (p^e) = den (p,e)+err (p,e) := by
  obtain ⟨base,one,two,step⟩ := OMA.CubeGap.local_counts p hp res
  have h := hp.two_le
  have ps : p-1+1=p := by omega
  induction e using Nat.strong_induction_on with
  | h e ih =>
    match e with
    | 0 => rw [base]; norm_num [den,err]; ring
    | 1 => rw [one]; norm_num [den,err]; ring
    | 2 =>
      have sq : p ≤ p^2 := by nlinarith
      rw [two]
      norm_num [den,err]
      linarith only [congrArg (fun z : ℕ => z*(p^2+p+1)) (Nat.sub_add_cancel sq)]
    | i+3 =>
      have h := ih i (by omega)
      have eq : err (p,i+3)=err (p,i) := by simp [err]
      have expand : den (p,i+3) = den (p,i) * p^3 := by
        simp only [den,show i+3+2=i+2+3 by omega,pow_add]
      rw [step,eq,expand]
      unfold den at *
      dsimp only at *
      grind +ring

theorem localRatio {p : ℕ} (hp : p.Prime) (res : p%3=2) (e : ℕ) :
    (p:ℚ)^2*ratio (p,e)*((p:ℚ)^e) =
      ((p:ℚ)^2+p+1)*cubes (p^e) := by
  have h : ((p:ℚ)^2+p+1)*cubes (p^e) = (den (p,e):ℚ)+err (p,e) := by
    exact_mod_cast exactCount hp res e
  have dp : (0:ℚ) < den (p,e) := by exact_mod_cast den_pos hp.one_lt
  rw [h,ratio]
  have form : (den (p,e):ℚ) = (p:ℚ)^2*p^e := by simp [den,pow_add,mul_comm]
  field_simp
  rw [form]

theorem base_pos {s : List ℕ} : 0 < (base s).2 := by
  induction s with
  | nil => decide
  | cons p ps ih =>
    rw [base]
    exact Nat.mul_pos (by omega) ih

theorem productForm {f : ℕ → ℕ} {s : List ℕ}
    (labels : ∀ p ∈ s, p.Prime ∧ p%3=2) :
    ((base s).1:ℚ) * remaining f (initial s) *
      (((s.map fun p => p^(f p)).prod : ℕ):ℚ) =
    ((base s).2:ℚ) * (((s.map fun p => cubes (p^(f p))).prod : ℕ):ℚ) := by
  induction s with
  | nil => simp [base,remaining,initial]
  | cons p ps ih =>
    have prev := ih (fun r hr => labels r (by simp [hr]))
    obtain ⟨pr,res⟩ := labels p (by simp)
    have eq := congrArg₂ (fun a b : ℚ => a*b) (localRatio pr res (f p)) prev
    simp only [base,initial,same,List.map_cons,List.prod_cons,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_add,Nat.cast_one]
    linarith only [eq]

theorem ratioCertificate {n : ℕ} (hn : 1 < n)
    (labels : ∀ q, q.Prime → q ∣ n → q%3=2) (hit : 3*cubes n=n+2) (size : 10^29 < n)
    (s : List ℕ) (nd : s.Nodup) (mem : s.toFinset=n.primeFactors) (checked : safe s=true) :
    False := by
  have prop (p : ℕ) (hp : p ∈ s) := Nat.mem_primeFactors.mp
    (show p ∈ n.primeFactors from mem ▸ List.mem_toFinset.mpr hp)
  have ok (p : ℕ) (hp : p ∈ s) : p.Prime ∧ p%3=2 :=
    ⟨(prop p hp).1,labels _ (prop p hp).1 (prop p hp).2.1⟩
  have fit : Fits n.factorization (initial s) := by
    apply initial_fits
    intro p h
    obtain ⟨pr,div,nz⟩ := prop _ h
    refine ⟨pr.one_lt,(pr.pow_dvd_iff_le_factorization nz).mp ?_⟩
    split
    · simpa using div
    · exact needSquare n hn labels hit p pr (by assumption) div
  have eq := productForm (f:=n.factorization) ok
  have a : (s.map fun p => p^n.factorization p).prod=n := by
    rw [← List.prod_toFinset _ nd,mem,← Nat.prod_primeFactors_pow_factorization (by omega)]
  have b : (s.map fun p => cubes (p^n.factorization p)).prod=cubes n := by
    rw [← List.prod_toFinset _ nd,mem]
    exact (show cubes n = ∏ p ∈ n.primeFactors, cubes (p^n.factorization p) by
      rw [Nat.multiplicative_factorization cubes L3_cubes_mul L1_cubes_one (by omega),
        Nat.prod_factorization_eq_prod_primeFactors]).symm
  rw [a,b] at eq
  have pos : (0:ℚ) < (base s).2 := by exact_mod_cast base_pos (s:=s)
  have np : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have big : (10:ℚ)^29 < n := by exact_mod_cast size
  have val : (3:ℚ)*cubes n=n+2 := by exact_mod_cast hit
  unfold safe at checked
  refine sound fit ?_ ?_ checked
  · push_cast
    apply (mul_lt_mul_iff_left₀ np).mp
    linarith only [eq,congrArg (fun z => ((base s).2:ℚ)*z) val,pos]
  · push_cast
    apply (mul_le_mul_iff_left₀ np).mp
    linarith only [congrArg (fun z : ℚ => z*10^29) eq,
      congrArg (fun z => ((base s).2:ℚ)*z*10^29) val,mul_lt_mul_of_pos_left big pos]

end CubicResidues.Interval
