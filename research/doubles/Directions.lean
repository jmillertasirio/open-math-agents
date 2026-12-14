import Standard

/-!
# Local directions of the diagonal form

A split prime r has −5(40n+23) a nonzero square. Above such a
prime, normalize a unit coordinate to 1 modulo any power of r.
The three charts overlap. The finite tests only need surjectivity.
-/

namespace Coupled

def Ray (q : ℤ) (t s : V) :=
  ∃ a, IsCoprime a q ∧ ∃ r : V, s=(t.scale a).add (r.scale q)

def V.red (t : V) (q : ℤ) : V := ⟨t.x%q,t.y%q,t.z%q⟩

theorem Ray.red {q a : ℤ} (t : V) (h : IsCoprime a q) :
    Ray q t ((t.scale a).red q) := by
  refine ⟨a,h,⟨-(t.x*a/q),-(t.y*a/q),-(t.z*a/q)⟩,?_⟩
  apply V.ext <;> simp only [V.red,V.scale,V.add,Int.emod_def] <;> ring


theorem Ray.mk {q : ℤ} {t s : V} {a : ℤ} (u : IsCoprime a q)
    (h : (s.sub (t.scale a)).divides q) : Ray q t s := by
  obtain ⟨r,e⟩ := h.out
  refine ⟨a,u,r,?_⟩
  rw [← e]
  apply V.ext <;> simp [V.add,V.scale,V.sub]

theorem Ray.symm {q : ℤ} {t s : V} (h : Ray q t s) : Ray q s t := by
  obtain ⟨a,⟨x,y,u⟩,v,rfl⟩ := h
  refine ⟨x,⟨a,y,by rwa [mul_comm a]⟩,(t.scale y).sub (v.scale x),?_⟩
  apply V.ext
  · simp only [V.scale,V.sub,V.add]; linear_combination -t.x*u
  · simp only [V.scale,V.sub,V.add]; linear_combination -t.y*u
  · simp only [V.scale,V.sub,V.add]; linear_combination -t.z*u

theorem Ray.trans {q : ℤ} {t s w : V} (h : Ray q t s) (g : Ray q s w) : Ray q t w := by
  obtain ⟨a,u,v,rfl⟩ := h
  obtain ⟨b,f,r,rfl⟩ := g
  refine ⟨a*b,u.mul_left f,(v.scale b).add r,?_⟩
  apply V.ext <;> simp only [V.scale,V.add] <;> ring

theorem Ray.drop {q d : ℤ} {t s : V} (h : Ray q t s) (f : d ∣ q) : Ray d t s := by
  obtain ⟨a,⟨x,y,e⟩,v,rfl⟩ := h
  obtain ⟨k,rfl⟩ := f
  refine ⟨a,⟨x,y*k,by linear_combination e⟩,v.scale k,?_⟩
  apply V.ext <;> simp only [V.scale,V.add] <;> ring

theorem Ray.swap {q : ℤ} {t s : V} (h : Ray q t s) :
    Ray q (Coupled.swap t) (Coupled.swap s) := by
  obtain ⟨a,u,v,rfl⟩ := h
  exact ⟨a,u,Coupled.swap v,rfl⟩

theorem Ray.div {q : ℤ} {t s : V} {B : M} (h : Ray q t s)
    (g : (B.ev t).divides q) : (B.ev s).divides q := by
  obtain ⟨a,_,r,rfl⟩ := h
  rw [right_add,right_scale,right_scale]
  exact div_add (div_mul g _) (div_scale _ _)

theorem form_scale {q : ℤ} {t s : V} {b : ℤ} (h : Ray q t s)
    (g : q ∣ b^2+5*Q t) (u : ¬ q ∣ Q t) :
    (∃ k : ℤ, q ∣ k^2+5*Q s) ∧ ¬ q ∣ Q s := by
  obtain ⟨a,ha,r,rfl⟩ := h
  let v := (t.scale a).add (r.scale q)
  have e : q ∣ Q v-a^2*Q t := by
    refine ⟨Q r*q+2*a*pair t r,?_⟩
    simp only [v,V.add,V.scale,Q,pair]
    ring
  constructor
  · refine ⟨a*b,?_⟩
    rw [show (a*b)^2+5*Q v=a^2*(b^2+5*Q t)+5*(Q v-a^2*Q t) by ring]
    exact dvd_add (dvd_mul_of_dvd_right g _) (dvd_mul_of_dvd_right e _)
  · intro w
    exact u (ha.pow_left.symm.dvd_of_dvd_mul_left ((dvd_sub_right w).mp e))

def digits (q : ℕ) : List ℤ := (List.range q).map (fun k : ℕ => (k:ℤ))

theorem mem_digits {q : ℕ} (h : 0<q) (x : ℤ) : x%q ∈ digits q := by
  have a := Int.emod_nonneg x (by omega : (q:ℤ)≠0)
  have b := Int.emod_lt_of_pos x (by omega : 0<(q:ℤ))
  have hq : (x%q).toNat ∈ List.range q := List.mem_range.mpr (by omega)
  have h' := List.mem_map_of_mem (f:=fun k : ℕ => (k:ℤ)) hq
  rw [Int.toNat_of_nonneg a] at h'
  exact h'

theorem inverse {x q : ℤ} (h : IsCoprime x q) (l : 1 < q) :
    ∃ a, IsCoprime a q ∧ x*a%q=1 := by
  obtain ⟨a,b,e⟩ := h
  refine ⟨a,⟨x,b,by rwa [mul_comm x]⟩,?_⟩
  have eq : x*a ≡ 1 [ZMOD q] := Int.modEq_iff_dvd.mpr ⟨b,by linarith⟩
  exact Eq.trans eq (Int.emod_eq_of_lt (by decide) l)


def Hit (p n : ℕ) : Prop :=
  ¬ (p:ℤ) ∣ m n ∧ ∃ b : ℤ, (p:ℤ) ∣ b^2+5*m n

structure Level (p q : ℕ) : Prop where
  prime : Nat.Prime p
  large : 1 < q
  power : ∃ k : ℕ, (q:ℤ) = (p:ℤ)^k

theorem Level.div {p q : ℕ} (l : Level p q) : (p:ℤ) ∣ (q:ℤ) := by
  obtain ⟨k,h⟩ := l.power
  have := l.large
  rcases k with _|k
  · rw [pow_zero] at h
    omega
  · rw [h,pow_succ]
    exact dvd_mul_left _ _

theorem Level.cop {p q n : ℕ} (l : Level p q) (h : Hit p n) : IsCoprime (q:ℤ) (m n) := by
  have pr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr l.prime
  obtain ⟨k,e⟩ := l.power
  rw [e]
  exact (pr.coprime_iff_not_dvd.mpr h.1).pow_left

def domain (q : ℕ) : List V :=
  (digits q).flatMap fun x => (digits q).flatMap fun y =>
    [⟨1,x,y⟩,⟨y,1,x⟩,⟨x,y,1⟩]

def cols (p q : ℕ) : List V :=
  let squares := (digits p).map fun (k : ℤ) => k^2%(p:ℤ)
  (domain q).filter fun v => decide (Q v%p≠0) && squares.contains ((-5*Q v)%p)

theorem domain_hit {p q : ℕ} (l : Level p q) {t : V} (u : ¬(p:ℤ) ∣ Q t) :
    ∃ v ∈ domain q, Ray q t v := by
  have pr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr l.prime
  have big := l.large
  have h : 0<q := by omega
  have inv (x : ℤ) (f : ¬(p:ℤ) ∣ x) : ∃ a, IsCoprime a (q:ℤ) ∧ x*a%q=1 := by
    apply inverse _ (by omega)
    obtain ⟨k,e⟩ := l.power
    rw [e]
    exact (pr.coprime_iff_not_dvd.mpr f).symm.pow_right
  by_cases x : (p:ℤ) ∣ t.x
  · by_cases y : (p:ℤ) ∣ t.y
    · have z : ¬(p:ℤ) ∣ t.z := fun z =>
        u (dot_of_dvd ⟨t.x,t.y,5*t.z⟩ x y z)
      obtain ⟨a,r,ha⟩ := inv _ z
      refine ⟨_,?_,Ray.red t r⟩
      refine List.mem_flatMap.mpr ⟨_,mem_digits h (t.x*a),List.mem_flatMap.mpr
        ⟨_,mem_digits h (t.y*a),?_⟩⟩
      simp [V.red,V.scale,ha]
    · obtain ⟨a,r,ha⟩ := inv _ y
      refine ⟨_,?_,Ray.red t r⟩
      refine List.mem_flatMap.mpr ⟨_,mem_digits h (t.z*a),List.mem_flatMap.mpr
        ⟨_,mem_digits h (t.x*a),?_⟩⟩
      simp [V.red,V.scale,ha]
  · obtain ⟨a,r,ha⟩ := inv _ x
    refine ⟨_,?_,Ray.red t r⟩
    refine List.mem_flatMap.mpr ⟨_,mem_digits h (t.y*a),List.mem_flatMap.mpr
      ⟨_,mem_digits h (t.z*a),?_⟩⟩
    simp [V.red,V.scale,ha]

theorem cols_hit {p q n : ℕ} (l : Level p q) (hit : Hit p n)
    {t : V} (h : Point n t) : ∃ v ∈ cols p q, Ray q v t := by
  rcases hit with ⟨u,b,hb⟩
  rw [← h.norm] at u hb
  obtain ⟨v,a,r⟩ := domain_hit l u
  obtain ⟨⟨k,z⟩,c⟩ := form_scale (r.drop l.div) hb u
  refine ⟨v,List.mem_filter.mpr ⟨a,?_⟩,r.symm⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · exact fun e => c (Int.dvd_iff_emod_eq_zero.mpr e)
  · have d : k^2 ≡ -5*Q v [ZMOD (p:ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      rw [show -5*Q v-k^2= -(k^2+5*Q v) by ring]
      exact dvd_neg.mpr z
    have e : (k%p)^2 ≡ k^2 [ZMOD (p:ℤ)] := (show k%(p:ℤ) ≡ k [ZMOD (p:ℤ)] from Int.emod_emod _ _).pow _
    simpa only [List.contains_iff_mem] using
      (show (-5*Q v)%p ∈ (digits p).map (fun (j : ℤ) => j^2%(p:ℤ)) from
        List.mem_map.mpr ⟨_,mem_digits l.prime.pos k,e.trans d⟩)

end Coupled
